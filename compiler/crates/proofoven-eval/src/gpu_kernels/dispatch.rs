use super::config::{
    DeviceMode, ExecutionBackend, KernelConfig, KernelOutcome, GPU_FALLBACK_WARNING,
};
use super::cpu_kernels::{intt_3329, ntt_3329, validate_ntt_len};
use super::simd::{simd_arx_chacha_qr_sweep, simd_batch_add_mod3329, simd_xor_bytes};
use super::simd_aes::simd_bitslice_aes_sbox_batch;
#[cfg(feature = "gpu-wgpu")]
use super::wgpu_backend;

// ============================================================================
// Device-Aware Tier-A Dispatch APIs (`KernelConfig` -> `KernelOutcome`)
// ============================================================================

/// Device-aware batch XOR using `wgpu` when available (`gpu-wgpu`) or safe `pulp` SIMD CPU.
pub fn batch_xor(a: &[u8], b: &[u8], config: KernelConfig) -> KernelOutcome<Vec<u8>> {
    assert_eq!(
        a.len(),
        b.len(),
        "batch_xor requires equal-length slices (got {} vs {})",
        a.len(),
        b.len()
    );

    #[cfg(feature = "gpu-wgpu")]
    if matches!(config.device, DeviceMode::Gpu | DeviceMode::Auto) {
        if let Ok(ctx) = wgpu_backend::global_wgpu_context() {
            if let Ok(value) = ctx.dispatch_batch_xor(a, b) {
                return KernelOutcome {
                    value,
                    backend: ExecutionBackend::WgpuGpu,
                    warning: None,
                };
            }
        }
    }

    let warning = if config.device == DeviceMode::Gpu {
        Some(GPU_FALLBACK_WARNING.to_string())
    } else {
        None
    };
    KernelOutcome {
        value: simd_xor_bytes(a, b),
        backend: ExecutionBackend::CpuSimd,
        warning,
    }
}

/// Device-aware batch addition modulo 3329 using `wgpu` when available or safe `pulp` SIMD CPU.
pub fn batch_add_mod3329(a: &[u16], b: &[u16], config: KernelConfig) -> KernelOutcome<Vec<u16>> {
    assert_eq!(
        a.len(),
        b.len(),
        "batch_add_mod3329 requires equal-length slices (got {} vs {})",
        a.len(),
        b.len()
    );

    #[cfg(feature = "gpu-wgpu")]
    if matches!(config.device, DeviceMode::Gpu | DeviceMode::Auto) {
        if let Ok(ctx) = wgpu_backend::global_wgpu_context() {
            if let Ok(value) = ctx.dispatch_batch_add_mod3329(a, b) {
                return KernelOutcome {
                    value,
                    backend: ExecutionBackend::WgpuGpu,
                    warning: None,
                };
            }
        }
    }

    let warning = if config.device == DeviceMode::Gpu {
        Some(GPU_FALLBACK_WARNING.to_string())
    } else {
        None
    };
    KernelOutcome {
        value: simd_batch_add_mod3329(a, b),
        backend: ExecutionBackend::CpuSimd,
        warning,
    }
}

/// Device-aware forward NTT modulo 3329 using `wgpu` when available or parallel CPU Rayon.
pub fn ntt_mod3329(
    coeffs: &[i64],
    config: KernelConfig,
) -> Result<KernelOutcome<Vec<i64>>, String> {
    validate_ntt_len(coeffs.len())?;

    #[cfg(feature = "gpu-wgpu")]
    if matches!(config.device, DeviceMode::Gpu | DeviceMode::Auto) {
        if let Ok(ctx) = wgpu_backend::global_wgpu_context() {
            if let Ok(value) = ctx.dispatch_ntt_mod3329(coeffs) {
                return Ok(KernelOutcome {
                    value,
                    backend: ExecutionBackend::WgpuGpu,
                    warning: None,
                });
            }
        }
    }

    let warning = if config.device == DeviceMode::Gpu {
        Some(GPU_FALLBACK_WARNING.to_string())
    } else {
        None
    };
    Ok(KernelOutcome {
        value: ntt_3329(coeffs)?,
        backend: ExecutionBackend::CpuRayon,
        warning,
    })
}

/// Device-aware inverse NTT modulo 3329 using `wgpu` when available or parallel CPU Rayon.
pub fn intt_mod3329(
    evals: &[i64],
    config: KernelConfig,
) -> Result<KernelOutcome<Vec<i64>>, String> {
    validate_ntt_len(evals.len())?;

    #[cfg(feature = "gpu-wgpu")]
    if matches!(config.device, DeviceMode::Gpu | DeviceMode::Auto) {
        if let Ok(ctx) = wgpu_backend::global_wgpu_context() {
            if let Ok(value) = ctx.dispatch_intt_mod3329(evals) {
                return Ok(KernelOutcome {
                    value,
                    backend: ExecutionBackend::WgpuGpu,
                    warning: None,
                });
            }
        }
    }

    let warning = if config.device == DeviceMode::Gpu {
        Some(GPU_FALLBACK_WARNING.to_string())
    } else {
        None
    };
    Ok(KernelOutcome {
        value: intt_3329(evals)?,
        backend: ExecutionBackend::CpuRayon,
        warning,
    })
}

/// Device-aware Tier-B AES S-box batch sweep using `wgpu` (`AES_SBOX_SWEEP_WGSL`) when
/// available (`gpu-wgpu`) or constant-time `pulp` SIMD Boyar-Peralta CPU fallback.
pub fn batch_aes_sbox_sweep(inputs: &[u8], config: KernelConfig) -> KernelOutcome<Vec<u8>> {
    #[cfg(feature = "gpu-wgpu")]
    if matches!(config.device, DeviceMode::Gpu | DeviceMode::Auto) {
        if let Ok(ctx) = wgpu_backend::global_wgpu_context() {
            if let Ok(value) = ctx.dispatch_aes_sbox_sweep(inputs) {
                return KernelOutcome {
                    value,
                    backend: ExecutionBackend::WgpuGpu,
                    warning: None,
                };
            }
        }
    }

    let warning = if config.device == DeviceMode::Gpu {
        Some(GPU_FALLBACK_WARNING.to_string())
    } else {
        None
    };
    KernelOutcome {
        value: simd_bitslice_aes_sbox_batch(inputs),
        backend: ExecutionBackend::CpuSimd,
        warning,
    }
}

/// Device-aware Tier-B ChaCha20 ARX quarter-round sweep using `wgpu` (`ARX_CHACHA_QR_SWEEP_WGSL`)
/// when available (`gpu-wgpu`) or safe `pulp` SIMD CPU fallback.
pub fn batch_arx_qr_sweep(
    states: &[[u32; 4]],
    config: KernelConfig,
) -> KernelOutcome<Vec<[u32; 4]>> {
    #[cfg(feature = "gpu-wgpu")]
    if matches!(config.device, DeviceMode::Gpu | DeviceMode::Auto) {
        if let Ok(ctx) = wgpu_backend::global_wgpu_context() {
            if let Ok(value) = ctx.dispatch_arx_qr_sweep(states) {
                return KernelOutcome {
                    value,
                    backend: ExecutionBackend::WgpuGpu,
                    warning: None,
                };
            }
        }
    }

    let warning = if config.device == DeviceMode::Gpu {
        Some(GPU_FALLBACK_WARNING.to_string())
    } else {
        None
    };
    KernelOutcome {
        value: simd_arx_chacha_qr_sweep(states),
        backend: ExecutionBackend::CpuSimd,
        warning,
    }
}
