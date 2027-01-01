/// ML-KEM / Kyber NTT prime modulus q = 3329 (q - 1 = 256 * 13).
pub const NTT_Q: i64 = 3329;

/// ML-KEM / Kyber NTT prime modulus as `u16`.
pub const NTT_Q_U16: u16 = 3329;

/// Structured warning emitted when `--device gpu` is requested without an active GPU adapter.
pub const GPU_FALLBACK_WARNING: &str =
    "W_GPU_FALLBACK_CPU: no GPU adapter active; executed deterministically on parallel CPU rayon backend";

// ============================================================================
// Unified Device / Kernel Dispatch Contract
// ============================================================================

/// Execution device selector for Tier-A cryptographic kernels.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub enum DeviceMode {
    /// Prefer GPU when available (with `gpu-wgpu`), otherwise silently run on CPU.
    #[default]
    Auto,
    /// Strictly execute on the deterministic CPU SIMD / Rayon backend.
    Cpu,
    /// Request GPU execution; emit `W_GPU_FALLBACK_CPU` if no GPU adapter is active.
    Gpu,
}

impl DeviceMode {
    /// Parse a CLI/config device string (`"auto" | "cpu" | "gpu"`).
    pub fn from_str_lossy(device: &str) -> Self {
        match device.trim().to_ascii_lowercase().as_str() {
            "gpu" => Self::Gpu,
            "cpu" => Self::Cpu,
            _ => Self::Auto,
        }
    }

    /// Strictly parse a device selector, rejecting unknown typos instead of
    /// silently falling back to `auto`.
    pub fn parse(device: &str) -> Result<Self, String> {
        match device.trim().to_ascii_lowercase().as_str() {
            "auto" => Ok(Self::Auto),
            "cpu" | "simd" => Ok(Self::Cpu),
            "gpu" => Ok(Self::Gpu),
            other => Err(format!(
                "invalid device `{other}` (expected auto|cpu|gpu)"
            )),
        }
    }
}

/// Configuration passed to device-aware Tier-A kernels.
#[derive(Debug, Clone, Copy, PartialEq, Eq, Default)]
pub struct KernelConfig {
    pub device: DeviceMode,
}

impl KernelConfig {
    pub const fn auto() -> Self {
        Self {
            device: DeviceMode::Auto,
        }
    }

    pub const fn cpu() -> Self {
        Self {
            device: DeviceMode::Cpu,
        }
    }

    pub const fn gpu() -> Self {
        Self {
            device: DeviceMode::Gpu,
        }
    }

    pub fn from_device_str(device: &str) -> Self {
        Self {
            device: DeviceMode::from_str_lossy(device),
        }
    }
}

/// Actual backend that executed a Tier-A kernel.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum ExecutionBackend {
    /// Safe `pulp` SIMD CPU backend.
    CpuSimd,
    /// Deterministic `rayon` / sequential CPU backend.
    CpuRayon,
    /// Real `wgpu` WebGPU/Vulkan/Metal/DX12 compute shader backend.
    WgpuGpu,
}

/// Structured result returned by device-aware Tier-A kernels.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelOutcome<T> {
    pub value: T,
    pub backend: ExecutionBackend,
    pub warning: Option<String>,
}

/// Whether the optional `gpu-wgpu` compute-shader backend is compiled in.
pub const fn wgpu_feature_enabled() -> bool {
    cfg!(feature = "gpu-wgpu")
}

/// Check `device` hint and return the structured GPU-to-CPU fallback warning if `"gpu"` was requested.
pub fn device_fallback_warning(device: &str) -> Option<String> {
    if device.trim().eq_ignore_ascii_case("gpu") {
        Some(GPU_FALLBACK_WARNING.to_string())
    } else {
        None
    }
}
