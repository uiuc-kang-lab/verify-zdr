# Candidate AArch64 instruction overlay

This patch extends the AArch64 decoder and instruction semantics in s2n-bignum commit `3ab28d28cda13171b41b572cb97091d9737810b9`. The proof checker applies it to a separate copy of the pinned source. The original model remains available for reproducing earlier results.

| Instruction form | Encoded fields admitted | Architectural result |
| --- | --- | --- |
| `BSL Vd.16B,Vn.16B,Vm.16B` | Q = 1, all three SIMD register fields | Each old destination bit selects the corresponding bit of Vn when set and Vm when clear. |
| `FMOV Sd,Wn` | 32-bit integer and single-precision scalar form | Bits 31–0 of Wn become bits 31–0 of Vd. Bits 127–32 of Vd become zero. The two scalar and four bulk ChaCha sites all use this encoding. |
| `BLR Xn` | The ordinary register-indirect branch-with-link encoding | Captures the old Xn, writes the next instruction address to X30 and sets PC to the captured target. The model records the same source/target jump event as its existing BL. |
| `CMEQ Vd.16B,Vn.16B,#0` | 16 byte lanes, zero immediate | Each zero source byte yields 0xff and every other byte yields zero. |
| `ADDP Vd.16B,Vn.16B,Vm.16B` | 16 byte lanes | The lower eight results are adjacent byte sums from Vn modulo 256. The upper eight come from Vm. |
| `UMOV Wd,Vn.H[index]` | 16-bit elements, lanes 0–7 | The selected lane zero-extends into the general-purpose destination. This decoder case uses the pinned model's existing UMOV operation. |

The architectural reference is Arm's *A64 Instruction Set Architecture*, DDI 0602, entries BSL, FMOV (general), BLR, CMEQ (zero), ADDP (vector) and UMOV. The same register model, SIMD availability and normal execution assumptions as the pinned s2n-bignum proofs apply. [Arm A64 ISA](https://developer.arm.com/documentation/ddi0602/latest) · [Pinned s2n-bignum source](https://github.com/awslabs/s2n-bignum/tree/3ab28d28cda13171b41b572cb97091d9737810b9/arm/proofs)

The HOL checks exercise the decoder and ARM instruction-stepping tactics. A separate comparison assembles the named instructions with Clang and executes a freestanding probe with QEMU. The probe checks vector results and the read-before-write ordering of `BLR X30`. Run it with Python 3.9 or later, Clang, LLD and QEMU user mode.

```sh
python3 experiments/static-sha256/arm-model/check_instructions.py
```

Supply `--clang`, `--lld` or `--qemu` to select tool paths.
