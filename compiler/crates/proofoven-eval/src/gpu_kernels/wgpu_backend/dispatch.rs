use super::super::config::NTT_Q;
use super::super::cpu_kernels::{mod_pow_3329, norm_q, validate_ntt_len, zeta_256};
use super::{WgpuDeviceContext, WgpuError};
use wgpu::util::DeviceExt;

fn checked_u32(val: usize, label: &str) -> Result<u32, WgpuError> {
    u32::try_from(val).map_err(|_| {
        WgpuError::DispatchFailed(format!("{label} size {val} overflows u32"))
    })
}

fn checked_u32_byte_len(word_len: usize, label: &str) -> Result<u64, WgpuError> {
    let bytes = word_len
        .checked_mul(core::mem::size_of::<u32>())
        .ok_or_else(|| {
            WgpuError::DispatchFailed(format!("{label} byte length overflows usize"))
        })?;
    u64::try_from(bytes).map_err(|_| {
        WgpuError::DispatchFailed(format!("{label} byte length overflows u64"))
    })
}

fn checked_workgroups(items: usize, label: &str) -> Result<u32, WgpuError> {
    let count = checked_u32(items, label)?;
    Ok(count.div_ceil(64))
}

impl WgpuDeviceContext {
    /// Dispatch `BATCH_XOR_WGSL` on GPU storage buffers and read back exact XOR bytes.
    pub fn dispatch_batch_xor(&self, a: &[u8], b: &[u8]) -> Result<Vec<u8>, WgpuError> {
        if a.len() != b.len() {
            return Err(WgpuError::DispatchFailed(format!(
                "dispatch_batch_xor length mismatch ({} vs {})",
                a.len(),
                b.len()
            )));
        }
        if a.is_empty() {
            return Ok(Vec::new());
        }

        let word_len = a.len().div_ceil(4);
        let mut a_words = vec![0u32; word_len];
        let mut b_words = vec![0u32; word_len];
        for (dst, chunk) in a_words.iter_mut().zip(a.chunks(4)) {
            let mut buf = [0u8; 4];
            buf[..chunk.len()].copy_from_slice(chunk);
            *dst = u32::from_le_bytes(buf);
        }
        for (dst, chunk) in b_words.iter_mut().zip(b.chunks(4)) {
            let mut buf = [0u8; 4];
            buf[..chunk.len()].copy_from_slice(chunk);
            *dst = u32::from_le_bytes(buf);
        }

        let byte_len = checked_u32_byte_len(word_len, "dispatch_batch_xor")?;
        let workgroups = checked_workgroups(word_len, "dispatch_batch_xor")?;
        let lhs_buf = self
            .device
            .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                label: Some("xor_lhs"),
                contents: bytemuck::cast_slice(&a_words),
                usage: wgpu::BufferUsages::STORAGE,
            });
        let rhs_buf = self
            .device
            .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                label: Some("xor_rhs"),
                contents: bytemuck::cast_slice(&b_words),
                usage: wgpu::BufferUsages::STORAGE,
            });
        let out_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("xor_out"),
            size: byte_len,
            usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });

        let bgl = self.batch_xor_pipeline.get_bind_group_layout(0);
        let bind_group = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: Some("xor_bg"),
            layout: &bgl,
            entries: &[
                wgpu::BindGroupEntry {
                    binding: 0,
                    resource: lhs_buf.as_entire_binding(),
                },
                wgpu::BindGroupEntry {
                    binding: 1,
                    resource: rhs_buf.as_entire_binding(),
                },
                wgpu::BindGroupEntry {
                    binding: 2,
                    resource: out_buf.as_entire_binding(),
                },
            ],
        });

        let mut encoder = self
            .device
            .create_command_encoder(&wgpu::CommandEncoderDescriptor {
                label: Some("xor_encoder"),
            });
        {
            let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
                label: Some("xor_pass"),
                timestamp_writes: None,
            });
            pass.set_pipeline(&self.batch_xor_pipeline);
            pass.set_bind_group(0, &bind_group, &[]);
            pass.dispatch_workgroups(workgroups, 1, 1);
        }

        let staging = self.readback_u32_buffer(&out_buf, byte_len, &mut encoder);
        let words = self.finish_and_read_u32s(encoder, &staging)?;

        let mut out = Vec::with_capacity(a.len());
        for &w in &words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out.truncate(a.len());
        Ok(out)
    }

    /// Dispatch `BATCH_ADD_MOD3329_WGSL` on GPU storage buffers.
    pub fn dispatch_batch_add_mod3329(
        &self,
        a: &[u16],
        b: &[u16],
    ) -> Result<Vec<u16>, WgpuError> {
        if a.len() != b.len() {
            return Err(WgpuError::DispatchFailed(format!(
                "dispatch_batch_add_mod3329 length mismatch ({} vs {})",
                a.len(),
                b.len()
            )));
        }
        if a.is_empty() {
            return Ok(Vec::new());
        }

        let a_u32: Vec<u32> = a.iter().map(|&x| x as u32).collect();
        let b_u32: Vec<u32> = b.iter().map(|&x| x as u32).collect();
        let byte_len = checked_u32_byte_len(a.len(), "dispatch_batch_add_mod3329")?;
        let workgroups = checked_workgroups(a.len(), "dispatch_batch_add_mod3329")?;

        let lhs_buf = self
            .device
            .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                label: Some("add3329_lhs"),
                contents: bytemuck::cast_slice(&a_u32),
                usage: wgpu::BufferUsages::STORAGE,
            });
        let rhs_buf = self
            .device
            .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                label: Some("add3329_rhs"),
                contents: bytemuck::cast_slice(&b_u32),
                usage: wgpu::BufferUsages::STORAGE,
            });
        let out_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("add3329_out"),
            size: byte_len,
            usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });

        let bgl = self.batch_add_mod3329_pipeline.get_bind_group_layout(0);
        let bind_group = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: Some("add3329_bg"),
            layout: &bgl,
            entries: &[
                wgpu::BindGroupEntry {
                    binding: 0,
                    resource: lhs_buf.as_entire_binding(),
                },
                wgpu::BindGroupEntry {
                    binding: 1,
                    resource: rhs_buf.as_entire_binding(),
                },
                wgpu::BindGroupEntry {
                    binding: 2,
                    resource: out_buf.as_entire_binding(),
                },
            ],
        });

        let mut encoder = self
            .device
            .create_command_encoder(&wgpu::CommandEncoderDescriptor {
                label: Some("add3329_encoder"),
            });
        {
            let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
                label: Some("add3329_pass"),
                timestamp_writes: None,
            });
            pass.set_pipeline(&self.batch_add_mod3329_pipeline);
            pass.set_bind_group(0, &bind_group, &[]);
            pass.dispatch_workgroups(workgroups, 1, 1);
        }

        let staging = self.readback_u32_buffer(&out_buf, byte_len, &mut encoder);
        let words = self.finish_and_read_u32s(encoder, &staging)?;
        let mut out = Vec::with_capacity(words.len());
        for w in words {
            out.push(u16::try_from(w).map_err(|_| {
                WgpuError::DispatchFailed(format!(
                    "dispatch_batch_add_mod3329 result {w} overflows u16"
                ))
            })?);
        }
        Ok(out)
    }

    fn dispatch_ntt_core(&self, input: &[i64], root: i64) -> Result<Vec<i64>, WgpuError> {
        let n = input.len();
        let log_n = n.trailing_zeros();

        // Bit-reversal permutation and reduction into [0, 3329).
        let mut bitrev = vec![0u32; n];
        for (i, &val) in input.iter().enumerate() {
            let rev = i.reverse_bits() >> (usize::BITS - log_n);
            bitrev[rev] = norm_q(val) as u32;
        }

        let byte_len = checked_u32_byte_len(n, "dispatch_ntt_core")?;
        let n_u32 = checked_u32(n, "dispatch_ntt_core")?;
        let data_buf = self
            .device
            .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                label: Some("ntt_data"),
                contents: bytemuck::cast_slice(&bitrev),
                usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
            });

        let bgl = self.ntt_stage_pipeline.get_bind_group_layout(0);
        let mut stage_bind_groups = Vec::with_capacity(log_n as usize);

        let mut len = 2usize;
        while len <= n {
            let half = len / 2;
            let wlen = mod_pow_3329(root, (n / len) as u64);
            let mut twiddles = Vec::with_capacity(half);
            let mut w = 1i64;
            for _ in 0..half {
                twiddles.push(w as u32);
                w = (w * wlen) % NTT_Q;
            }

            let params_words: [u32; 4] = [
                n_u32,
                checked_u32(len, "dispatch_ntt_core stage len")?,
                checked_u32(half, "dispatch_ntt_core stage half")?,
                0u32,
            ];
            let params_buf =
                self.device
                    .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                        label: Some("ntt_stage_params"),
                        contents: bytemuck::cast_slice(&params_words),
                        usage: wgpu::BufferUsages::UNIFORM,
                    });
            let twiddle_buf =
                self.device
                    .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                        label: Some("ntt_stage_twiddles"),
                        contents: bytemuck::cast_slice(&twiddles),
                        usage: wgpu::BufferUsages::STORAGE,
                    });
            let bg = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
                label: Some("ntt_stage_bg"),
                layout: &bgl,
                entries: &[
                    wgpu::BindGroupEntry {
                        binding: 0,
                        resource: params_buf.as_entire_binding(),
                    },
                    wgpu::BindGroupEntry {
                        binding: 1,
                        resource: twiddle_buf.as_entire_binding(),
                    },
                    wgpu::BindGroupEntry {
                        binding: 2,
                        resource: data_buf.as_entire_binding(),
                    },
                ],
            });
            stage_bind_groups.push(bg);
            len <<= 1;
        }

        let workgroups = checked_workgroups(n / 2, "dispatch_ntt_core")?;
        let mut encoder = self
            .device
            .create_command_encoder(&wgpu::CommandEncoderDescriptor {
                label: Some("ntt_encoder"),
            });
        for bg in &stage_bind_groups {
            let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
                label: Some("ntt_stage_pass"),
                timestamp_writes: None,
            });
            pass.set_pipeline(&self.ntt_stage_pipeline);
            pass.set_bind_group(0, bg, &[]);
            pass.dispatch_workgroups(workgroups, 1, 1);
        }

        let staging = self.readback_u32_buffer(&data_buf, byte_len, &mut encoder);
        let words = self.finish_and_read_u32s(encoder, &staging)?;
        Ok(words.into_iter().map(|w| w as i64).collect())
    }

    /// Dispatch multi-stage forward NTT modulo 3329 on GPU (`NTT_STAGE_MOD3329_WGSL`).
    pub fn dispatch_ntt_mod3329(&self, coeffs: &[i64]) -> Result<Vec<i64>, WgpuError> {
        validate_ntt_len(coeffs.len()).map_err(WgpuError::DispatchFailed)?;
        let n = coeffs.len();
        let omega = mod_pow_3329(zeta_256(), (256 / n) as u64);
        self.dispatch_ntt_core(coeffs, omega)
    }

    /// Dispatch multi-stage inverse NTT modulo 3329 on GPU (`NTT_STAGE_MOD3329_WGSL`).
    pub fn dispatch_intt_mod3329(&self, evals: &[i64]) -> Result<Vec<i64>, WgpuError> {
        validate_ntt_len(evals.len()).map_err(WgpuError::DispatchFailed)?;
        let n = evals.len();
        let omega = mod_pow_3329(zeta_256(), (256 / n) as u64);
        let omega_inv = mod_pow_3329(omega, (n - 1) as u64);
        let mut out = self.dispatch_ntt_core(evals, omega_inv)?;
        let n_inv = mod_pow_3329(n as i64, (NTT_Q - 2) as u64);
        for x in &mut out {
            *x = (*x * n_inv) % NTT_Q;
        }
        Ok(out)
    }

    /// Dispatch Tier-B `AES_SBOX_SWEEP_WGSL` on GPU storage buffers and read back exact S-box bytes.
    pub fn dispatch_aes_sbox_sweep(&self, inputs: &[u8]) -> Result<Vec<u8>, WgpuError> {
        if inputs.is_empty() {
            return Ok(Vec::new());
        }

        let word_len = inputs.len().div_ceil(4);
        let mut in_words = vec![0u32; word_len];
        for (dst, chunk) in in_words.iter_mut().zip(inputs.chunks(4)) {
            let mut buf = [0u8; 4];
            buf[..chunk.len()].copy_from_slice(chunk);
            *dst = u32::from_le_bytes(buf);
        }

        let byte_len = checked_u32_byte_len(word_len, "dispatch_aes_sbox_sweep")?;
        let workgroups = checked_workgroups(word_len, "dispatch_aes_sbox_sweep")?;
        let in_buf = self
            .device
            .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                label: Some("aes_sbox_in"),
                contents: bytemuck::cast_slice(&in_words),
                usage: wgpu::BufferUsages::STORAGE,
            });
        let out_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("aes_sbox_out"),
            size: byte_len,
            usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });

        let bgl = self.aes_sbox_sweep_pipeline.get_bind_group_layout(0);
        let bind_group = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: Some("aes_sbox_bg"),
            layout: &bgl,
            entries: &[
                wgpu::BindGroupEntry {
                    binding: 0,
                    resource: in_buf.as_entire_binding(),
                },
                wgpu::BindGroupEntry {
                    binding: 1,
                    resource: out_buf.as_entire_binding(),
                },
            ],
        });

        let mut encoder = self
            .device
            .create_command_encoder(&wgpu::CommandEncoderDescriptor {
                label: Some("aes_sbox_encoder"),
            });
        {
            let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
                label: Some("aes_sbox_pass"),
                timestamp_writes: None,
            });
            pass.set_pipeline(&self.aes_sbox_sweep_pipeline);
            pass.set_bind_group(0, &bind_group, &[]);
            pass.dispatch_workgroups(workgroups, 1, 1);
        }

        let staging = self.readback_u32_buffer(&out_buf, byte_len, &mut encoder);
        let words = self.finish_and_read_u32s(encoder, &staging)?;

        let mut out = Vec::with_capacity(inputs.len());
        for &w in &words {
            out.extend_from_slice(&w.to_le_bytes());
        }
        out.truncate(inputs.len());
        Ok(out)
    }

    /// Dispatch Tier-B `ARX_CHACHA_QR_SWEEP_WGSL` on GPU storage buffers across 4-word states.
    pub fn dispatch_arx_qr_sweep(
        &self,
        states: &[[u32; 4]],
    ) -> Result<Vec<[u32; 4]>, WgpuError> {
        if states.is_empty() {
            return Ok(Vec::new());
        }

        let flat_in: Vec<u32> = states.iter().flat_map(|s| s.iter().copied()).collect();
        let byte_len = checked_u32_byte_len(flat_in.len(), "dispatch_arx_qr_sweep")?;
        let workgroups = checked_workgroups(states.len(), "dispatch_arx_qr_sweep")?;

        let in_buf = self
            .device
            .create_buffer_init(&wgpu::util::BufferInitDescriptor {
                label: Some("arx_qr_in"),
                contents: bytemuck::cast_slice(&flat_in),
                usage: wgpu::BufferUsages::STORAGE,
            });
        let out_buf = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("arx_qr_out"),
            size: byte_len,
            usage: wgpu::BufferUsages::STORAGE | wgpu::BufferUsages::COPY_SRC,
            mapped_at_creation: false,
        });

        let bgl = self.arx_qr_sweep_pipeline.get_bind_group_layout(0);
        let bind_group = self.device.create_bind_group(&wgpu::BindGroupDescriptor {
            label: Some("arx_qr_bg"),
            layout: &bgl,
            entries: &[
                wgpu::BindGroupEntry {
                    binding: 0,
                    resource: in_buf.as_entire_binding(),
                },
                wgpu::BindGroupEntry {
                    binding: 1,
                    resource: out_buf.as_entire_binding(),
                },
            ],
        });

        let mut encoder = self
            .device
            .create_command_encoder(&wgpu::CommandEncoderDescriptor {
                label: Some("arx_qr_encoder"),
            });
        {
            let mut pass = encoder.begin_compute_pass(&wgpu::ComputePassDescriptor {
                label: Some("arx_qr_pass"),
                timestamp_writes: None,
            });
            pass.set_pipeline(&self.arx_qr_sweep_pipeline);
            pass.set_bind_group(0, &bind_group, &[]);
            pass.dispatch_workgroups(workgroups, 1, 1);
        }

        let staging = self.readback_u32_buffer(&out_buf, byte_len, &mut encoder);
        let words = self.finish_and_read_u32s(encoder, &staging)?;
        Ok(words
            .chunks_exact(4)
            .map(|c| [c[0], c[1], c[2], c[3]])
            .collect())
    }
}
