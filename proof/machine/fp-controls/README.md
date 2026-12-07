# FPCR at the ARM64 worker's service call

The worker enters the linked service at `0xb05778` with FPCR zero on the guarded path through `LinuxPlatform::session`. This supplies the arithmetic controls used by the BF16 normalization, matrix-vector and rotary proofs. The original and framed service images have the same worker and guard instructions. [Decoder FP contract](../../model-decoder/RMSNORM.md) · [Results and source identities](evidence.json)

| Checked location | Effect |
| --- | --- |
| Setup at `0xb0ea00` | Writes zero to FPCR and FPSR, executes ISB, and tail-calls the readback with the worker's return address. |
| Readback at `0xb0e9f0` | Reads FPCR, compares all 64 bits with zero and returns the resulting Boolean in W0. Sticky FPSR flags do not affect the predicate. |
| Session guards at `0xb0cab4` and `0xb0d360` | A false result branches to a path that cannot reach the service call. Both successful guards dominate the call in the 653-instruction session graph. Six integer additions set up the arguments between the last test and the call. |

The checker validates the static AArch64 ELF load layout and scans every four-byte-aligned instruction slot of every executable page. It includes the file bytes before and after the ELF segment that a Linux page mapping can expose. For 4 KiB, 16 KiB and 64 KiB page granules this covers 154,624, 155,648 and 163,840 words, respectively. The sole encoding of `MSR FPCR,Xt` in each scan is `MSR FPCR,XZR` at setup. A strict Verus induction over finite instruction traces allows an arbitrary value for every general register operand. Starting from zero, every prefix still has FPCR zero. The scan also covers the linked decoder's instruction fetches irrespective of caller branch choices. [Word scan and guard graph](check_fp_controls.py) · [Readback, setup and trace induction](fp_control_trace.rs)

The result models ordinary AArch64 EL0 instruction effects on FPCR. It assumes FP access is enabled, the checked bytes and permissions are intact, execution uses the image's analyzed pages, and calls in the session return to their ABI continuation when they return. A nonlocal transfer, execution in other mappings, or a kernel, signal handler or debugger restoring thread state needs its own preservation argument. The result supplies no hardware or release approval. FPSR can accumulate exceptions during inference. [Source setup and guards](../../../tee/nitro/src/bin/service.rs) · [FP register adapter](../../../tee/nitro/src/bin/service/fp_environment.rs)

The independent execution fixture calls the two unmodified helpers at their original virtual addresses. It checks the rounding, flush-to-zero and default-NaN control bits, each with clear and set sticky status. Each of the two images was exercised on the QEMU `max` and `cortex-a53` CPU models. [Calls and expected values](fp_controls_vectors.py) · [ARM64 fixture](fp_controls_fixture.S)

```sh
source scripts/env.sh
python3 proof/machine/fp-controls/check_fp_controls.py /path/to/nitro-service --verus "$ZDR_VERUS" --controls
python3 proof/machine/fp-controls/fp_controls_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
