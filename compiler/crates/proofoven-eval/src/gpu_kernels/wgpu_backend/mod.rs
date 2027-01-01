mod dispatch;

use super::shaders::{
    AES_SBOX_SWEEP_WGSL, ARX_CHACHA_QR_SWEEP_WGSL, BATCH_ADD_MOD3329_WGSL, BATCH_XOR_WGSL,
    NTT_STAGE_MOD3329_WGSL,
};
use std::sync::OnceLock;

/// Errors returned when probing or dispatching on the `wgpu` GPU backend.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum WgpuError {
    /// No compatible hardware or software `wgpu` adapter is available on this host.
    WgpuUnavailable(String),
    /// A compute pipeline dispatch or buffer map operation failed.
    DispatchFailed(String),
}

impl core::fmt::Display for WgpuError {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::WgpuUnavailable(msg) => write!(f, "WgpuUnavailable: {msg}"),
            Self::DispatchFailed(msg) => write!(f, "DispatchFailed: {msg}"),
        }
    }
}

impl std::error::Error for WgpuError {}

/// Parse, validate, and lower a WGSL compute shader to SPIR-V words via `naga`.
///
/// Guarantees syntax checking, type checking, binding validation, and SPIR-V codegen
/// even on headless hosts with no physical GPU attached.
pub fn validate_wgsl_shader(source: &str) -> Result<Vec<u32>, String> {
    let module = naga::front::wgsl::parse_str(source)
        .map_err(|err| format!("WGSL parse error: {}", err.emit_to_string(source)))?;
    let mut validator = naga::valid::Validator::new(
        naga::valid::ValidationFlags::all(),
        naga::valid::Capabilities::all(),
    );
    let info = validator
        .validate(&module)
        .map_err(|err| format!("WGSL validation error: {err}"))?;
    let spv_words =
        naga::back::spv::write_vec(&module, &info, &naga::back::spv::Options::default(), None)
            .map_err(|err| format!("SPIR-V lowering error: {err}"))?;
    if spv_words.is_empty() {
        return Err("SPIR-V lowering produced empty module".to_string());
    }
    Ok(spv_words)
}

/// Active `wgpu` GPU compute device context with compiled compute pipelines.
pub struct WgpuDeviceContext {
    pub(super) device: wgpu::Device,
    queue: wgpu::Queue,
    adapter_info: wgpu::AdapterInfo,
    is_fallback: bool,
    pub(super) batch_xor_pipeline: wgpu::ComputePipeline,
    pub(super) batch_add_mod3329_pipeline: wgpu::ComputePipeline,
    pub(super) ntt_stage_pipeline: wgpu::ComputePipeline,
    pub(super) aes_sbox_sweep_pipeline: wgpu::ComputePipeline,
    pub(super) arx_qr_sweep_pipeline: wgpu::ComputePipeline,
}

/// Type alias for `WgpuDeviceContext`.
pub type WgpuBackend = WgpuDeviceContext;

impl core::fmt::Debug for WgpuDeviceContext {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("WgpuDeviceContext")
            .field("adapter", &self.adapter_info.name)
            .field("backend", &self.adapter_info.backend)
            .field("device_type", &self.adapter_info.device_type)
            .field("is_fallback", &self.is_fallback)
            .finish()
    }
}

impl WgpuDeviceContext {
    /// Probe `wgpu::Instance::default()` for a hardware adapter first, then fall back to
    /// `force_fallback_adapter: true` (e.g., Mesa Lavapipe / llvmpipe). Never panics.
    pub fn try_init() -> Result<Self, WgpuError> {
        std::panic::catch_unwind(Self::try_init_inner).unwrap_or_else(|_| {
            Err(WgpuError::WgpuUnavailable(
                "wgpu adapter probe panicked in host driver".to_string(),
            ))
        })
    }

    fn try_init_inner() -> Result<Self, WgpuError> {
        let instance = wgpu::Instance::default();

        let (adapter, is_fallback) = if let Some(hw) = pollster::block_on(
            instance.request_adapter(&wgpu::RequestAdapterOptions {
                power_preference: wgpu::PowerPreference::HighPerformance,
                compatible_surface: None,
                force_fallback_adapter: false,
            }),
        ) {
            let info = hw.get_info();
            let software = matches!(info.device_type, wgpu::DeviceType::Cpu);
            (hw, software)
        } else if let Some(sw) = pollster::block_on(instance.request_adapter(
            &wgpu::RequestAdapterOptions {
                power_preference: wgpu::PowerPreference::LowPower,
                compatible_surface: None,
                force_fallback_adapter: true,
            },
        )) {
            (sw, true)
        } else {
            return Err(WgpuError::WgpuUnavailable(
                "no hardware or software wgpu adapter found".to_string(),
            ));
        };

        let adapter_info = adapter.get_info();
        let (device, queue) = pollster::block_on(adapter.request_device(
            &wgpu::DeviceDescriptor {
                label: Some("proofoven-tier-a-compute"),
                required_features: wgpu::Features::empty(),
                required_limits: wgpu::Limits::downlevel_defaults()
                    .using_resolution(adapter.limits()),
                memory_hints: wgpu::MemoryHints::Performance,
            },
            None,
        ))
        .map_err(|e| WgpuError::WgpuUnavailable(format!("request_device failed: {e}")))?;

        let xor_shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("proofoven_batch_xor"),
            source: wgpu::ShaderSource::Wgsl(BATCH_XOR_WGSL.into()),
        });
        let batch_xor_pipeline =
            device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                label: Some("proofoven_batch_xor_pipeline"),
                layout: None,
                module: &xor_shader,
                entry_point: Some("main"),
                compilation_options: wgpu::PipelineCompilationOptions::default(),
                cache: None,
            });

        let add_shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("proofoven_batch_add_mod3329"),
            source: wgpu::ShaderSource::Wgsl(BATCH_ADD_MOD3329_WGSL.into()),
        });
        let batch_add_mod3329_pipeline =
            device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                label: Some("proofoven_batch_add_mod3329_pipeline"),
                layout: None,
                module: &add_shader,
                entry_point: Some("main"),
                compilation_options: wgpu::PipelineCompilationOptions::default(),
                cache: None,
            });

        let ntt_shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("proofoven_ntt_stage_mod3329"),
            source: wgpu::ShaderSource::Wgsl(NTT_STAGE_MOD3329_WGSL.into()),
        });
        let ntt_stage_pipeline =
            device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                label: Some("proofoven_ntt_stage_mod3329_pipeline"),
                layout: None,
                module: &ntt_shader,
                entry_point: Some("main"),
                compilation_options: wgpu::PipelineCompilationOptions::default(),
                cache: None,
            });

        let aes_sbox_shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("proofoven_aes_sbox_sweep"),
            source: wgpu::ShaderSource::Wgsl(AES_SBOX_SWEEP_WGSL.into()),
        });
        let aes_sbox_sweep_pipeline =
            device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                label: Some("proofoven_aes_sbox_sweep_pipeline"),
                layout: None,
                module: &aes_sbox_shader,
                entry_point: Some("main"),
                compilation_options: wgpu::PipelineCompilationOptions::default(),
                cache: None,
            });

        let arx_qr_shader = device.create_shader_module(wgpu::ShaderModuleDescriptor {
            label: Some("proofoven_arx_chacha_qr_sweep"),
            source: wgpu::ShaderSource::Wgsl(ARX_CHACHA_QR_SWEEP_WGSL.into()),
        });
        let arx_qr_sweep_pipeline =
            device.create_compute_pipeline(&wgpu::ComputePipelineDescriptor {
                label: Some("proofoven_arx_chacha_qr_sweep_pipeline"),
                layout: None,
                module: &arx_qr_shader,
                entry_point: Some("main"),
                compilation_options: wgpu::PipelineCompilationOptions::default(),
                cache: None,
            });

        Ok(Self {
            device,
            queue,
            adapter_info,
            is_fallback,
            batch_xor_pipeline,
            batch_add_mod3329_pipeline,
            ntt_stage_pipeline,
            aes_sbox_sweep_pipeline,
            arx_qr_sweep_pipeline,
        })
    }

    /// Adapter metadata reported by `wgpu`.
    pub fn adapter_info(&self) -> &wgpu::AdapterInfo {
        &self.adapter_info
    }

    /// True if the active adapter is a CPU/software fallback adapter (e.g. Lavapipe).
    pub fn is_fallback_adapter(&self) -> bool {
        self.is_fallback
    }

    pub(super) fn readback_u32_buffer(
        &self,
        src: &wgpu::Buffer,
        byte_len: u64,
        encoder: &mut wgpu::CommandEncoder,
    ) -> wgpu::Buffer {
        let staging = self.device.create_buffer(&wgpu::BufferDescriptor {
            label: Some("proofoven_readback_staging"),
            size: byte_len,
            usage: wgpu::BufferUsages::MAP_READ | wgpu::BufferUsages::COPY_DST,
            mapped_at_creation: false,
        });
        encoder.copy_buffer_to_buffer(src, 0, &staging, 0, byte_len);
        staging
    }

    pub(super) fn finish_and_read_u32s(
        &self,
        encoder: wgpu::CommandEncoder,
        staging: &wgpu::Buffer,
    ) -> Result<Vec<u32>, WgpuError> {
        self.queue.submit(Some(encoder.finish()));

        let slice = staging.slice(..);
        let (tx, rx) = std::sync::mpsc::channel();
        slice.map_async(wgpu::MapMode::Read, move |res| {
            let _ = tx.send(res);
        });
        self.device.poll(wgpu::Maintain::Wait);
        rx.recv()
            .map_err(|e| WgpuError::DispatchFailed(format!("map channel closed: {e}")))?
            .map_err(|e| WgpuError::DispatchFailed(format!("buffer map failed: {e}")))?;

        let mapped = slice.get_mapped_range();
        let words: Vec<u32> = bytemuck::cast_slice(&mapped).to_vec();
        drop(mapped);
        staging.unmap();
        Ok(words)
    }

}

pub(super) fn global_wgpu_context() -> Result<&'static WgpuDeviceContext, &'static WgpuError> {
    static CTX: OnceLock<Result<WgpuDeviceContext, WgpuError>> = OnceLock::new();
    CTX.get_or_init(WgpuDeviceContext::try_init).as_ref()
}
