//! Per-thread IEEE floating-point controls for the measured service worker.
//!
//! The architecture contract still requires the OS and any signal handler to
//! preserve these controls during inference. This module does not certify the
//! compiler, CPU or floating-point exception/timing observations.

/// Establish round-to-nearest-even, gradual underflow and masked FP exceptions.
/// A failed readback must stop the worker before it processes plaintext.
#[inline(never)]
pub fn establish() -> bool {
    #[cfg(target_arch = "aarch64")]
    {
        // SAFETY: FPCR/FPSR are thread-local architectural FP registers exposed
        // at EL0 when floating point is enabled. All-zero FPCR selects standard
        // IEEE behavior: RNE, FZ/FZ16/DN/AHP/AH/FIZ off and exception traps off.
        // ISB orders the control-register update before subsequent execution.
        // No `nomem`/`pure` option permits treating this as a movable pure read.
        unsafe {
            core::arch::asm!("msr fpcr, xzr", "msr fpsr, xzr", "isb",
                options(nostack, preserves_flags));
        }
        valid()
    }
    #[cfg(target_arch = "x86_64")]
    {
        let mxcsr: u32 = 0x1f80;
        let x87_control: u16 = 0x037f;
        // SAFETY: both memory operands are initialized and correctly sized.
        // MXCSR selects RNE, no DAZ/FTZ and masked exceptions. The x87 control
        // word also selects RNE and masked exceptions; Rust scalar f32 uses SSE.
        unsafe {
            core::arch::asm!("ldmxcsr [{mx}]", "fldcw [{cw}]", "fnclex",
                mx = in(reg) &mxcsr, cw = in(reg) &x87_control,
                options(nostack, preserves_flags));
        }
        valid()
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    { false }
}

/// Sticky exception status is allowed; changes to arithmetic controls are not.
#[inline(never)]
pub fn valid() -> bool {
    #[cfg(target_arch = "aarch64")]
    {
        let control: u64;
        // SAFETY: reading this EL0 FP control register does not dereference any
        // memory or alter it. The architecture must enable FP for this thread.
        unsafe {
            core::arch::asm!("mrs {control}, fpcr", control = out(reg) control,
                options(nostack, preserves_flags));
        }
        control == 0
    }
    #[cfg(target_arch = "x86_64")]
    {
        let mut mxcsr = 0u32;
        let mut x87_control = 0u16;
        // SAFETY: operands point to live writable objects of the exact sizes.
        unsafe {
            core::arch::asm!("stmxcsr [{mx}]", "fnstcw [{cw}]",
                mx = in(reg) &mut mxcsr, cw = in(reg) &mut x87_control,
                options(nostack, preserves_flags));
        }
        mxcsr & !0x3f == 0x1f80 && x87_control == 0x037f
    }
    #[cfg(not(any(target_arch = "aarch64", target_arch = "x86_64")))]
    { false }
}

#[cfg(all(test, target_arch = "aarch64"))]
mod tests {
    struct Restore(u64);
    impl Drop for Restore {
        fn drop(&mut self) {
            // SAFETY: restore the control word captured on this same thread.
            unsafe { core::arch::asm!("msr fpcr, {x}", "isb", x = in(reg) self.0,
                options(nostack, preserves_flags)); }
        }
    }

    #[test]
    fn rejects_changed_rounding_subnormal_and_nan_controls() {
        let old: u64;
        // SAFETY: same per-thread register operations as the production code.
        unsafe { core::arch::asm!("mrs {x}, fpcr", x = out(reg) old,
            options(nostack, preserves_flags)); }
        let _restore = Restore(old);
        assert!(super::establish());
        for mask in [1u64 << 22, 1 << 23, 1 << 24, 1 << 25, 1 << 19] {
            unsafe { core::arch::asm!("msr fpcr, {x}", "isb", x = in(reg) mask,
                options(nostack, preserves_flags)); }
            assert!(!super::valid());
            assert!(super::establish());
        }
    }

    #[test]
    fn accepts_sticky_status_with_unchanged_controls() {
        assert!(super::establish());
        // SAFETY: sets only the accumulated invalid-operation status flag.
        unsafe { core::arch::asm!("msr fpsr, {x}", x = in(reg) 1u64,
            options(nostack, preserves_flags)); }
        assert!(super::valid());
        assert!(super::establish());
    }
}

#[cfg(all(test, target_arch = "x86_64"))]
mod tests {
    struct Restore { mxcsr: u32, x87: u16 }
    impl Drop for Restore {
        fn drop(&mut self) {
            // SAFETY: restore initialized control values captured on this thread.
            unsafe { core::arch::asm!("ldmxcsr [{mx}]", "fldcw [{cw}]",
                mx = in(reg) &self.mxcsr, cw = in(reg) &self.x87,
                options(nostack, preserves_flags)); }
        }
    }
    fn capture() -> Restore {
        let mut original = Restore { mxcsr: 0, x87: 0 };
        // SAFETY: operands are live writable objects with the required sizes.
        unsafe { core::arch::asm!("stmxcsr [{mx}]", "fnstcw [{cw}]",
            mx = in(reg) &mut original.mxcsr, cw = in(reg) &mut original.x87,
            options(nostack, preserves_flags)); }
        original
    }
    #[test]
    fn rejects_changed_rounding_and_subnormal_controls() {
        let _restore = capture();
        assert!(super::establish());
        for control in [0x3f80u32, 0x5f80, 0x9f80, 0x1fc0] {
            // SAFETY: these are valid MXCSR values with exceptions masked.
            unsafe { core::arch::asm!("ldmxcsr [{x}]", x = in(reg) &control,
                options(nostack, preserves_flags)); }
            assert!(!super::valid());
            assert!(super::establish());
        }
        let changed_x87 = 0x077fu16;
        // SAFETY: change rounding direction without unmasking exceptions.
        unsafe { core::arch::asm!("fldcw [{x}]", x = in(reg) &changed_x87,
            options(nostack, preserves_flags)); }
        assert!(!super::valid());
        assert!(super::establish());
    }
    #[test]
    fn accepts_sticky_status_with_unchanged_controls() {
        let _restore = capture();
        assert!(super::establish());
        let sticky = 0x1f81u32;
        // SAFETY: set an accrued status flag with unchanged control bits.
        unsafe { core::arch::asm!("ldmxcsr [{x}]", x = in(reg) &sticky,
            options(nostack, preserves_flags)); }
        assert!(super::valid());
    }
}
