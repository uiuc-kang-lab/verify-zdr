# Compiled direct K/V publication candidate

On the separately rebuilt ARM64 service, a successful append copies each of 2,048 words directly from the decoder's live vectors to its cache slot. The first 1,024 words come from the key and the next 1,024 from the value. The caller stores two pointers and two lengths on its stack. The publisher saves only its frame pointer and link register on its own stack. This path eliminates the 8,192-byte temporary measured on the earlier images. [Source candidate](README.md) · [Machine checker](check_native.py) · [Acceptance records](native-evidence.json)

| Build identity | SHA-256 |
| --- | --- |
| Historical framed service, linked | `d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded` |
| Direct publication candidate, linked | `46d3c77da338790665bc581297d5679685667d941b7397a1d9dc36ee339595ea` |
| Direct publication candidate, stripped | `edc1f215324fa3a374b434d7a515409c837eb10bab479a6bf0ec2aaf2116cf51` |

The source tree is `49183ae8a4706b31a9d7a4dba6ebda34e6beef0b`. The checker binds the selected ELF digest, actual AArch64 symbol addresses, sizes, aliases and executable bytes. Walking all 1,607 local caller instructions gives a maximum private decoder frame of **912 bytes**, down from 8,576 bytes in the framed image. It checks each local branch, merge and normal return under the standard callee-preservation premise for SP. The 328-byte publisher uses a 16-byte frame. The model assumes ordinary mapped memory, nonwrapping, mutually disjoint owner, cache and stack spans, and exclusive access. The two halves are within the owner. [Candidate symbol binding](layout.json) · [Caller frame walk](stack_frame.py)

The checker executes the pointer setup and the later successful guard/descriptor cut, which passes the decoder's session and the borrowed vectors to the true `Session::append_input`. The intervening layers must preserve the two saved pointer slots. Its bit-vector and byte-array obligations check the frame, accepted entry, key, value and last-value iterations, and the original return. For an arbitrary valid starting count, enough capacity and each of the 2,048 indices, the source load is exactly four bytes. Its unmodified bits are written to the corresponding cache word, the used count increments by one, and all other bytes survive that iteration. The loop rank reaches the final index without a bounds error. A separate integer proof checks both owner ranges, nonoverlap, preservation of prior and future cache words and the capacity bound. Four semantic mutations each produced a satisfiable counterexample to their affected machine property. [Instruction transitions](publish_machine.py) · [Native cutpoints](publish_proof.py)

Two checkpoint comparisons ran the normal constructor and complete decoder through all 28 layers on both the framed and candidate executables. For public token 17 on QEMU `max` and token 151,935 on `cortex-a53`, every one of the 57,344 live cache words and 151,936 public logits matched byte-for-byte. Each logit digest also matches the existing independent final-normalization and vocabulary reference. These runs read the cache and logits through the fixture's live buffers. [Comparison harness](compare_model.py) · [Terminal reference](../../proof/model-decoder/TERMINAL-LOGITS.md)

The full candidate inference crate passed its normal `scripts/verify.sh` entry point with 422 verified obligations and zero errors. The optimized Cargo cache and attention regression suites passed all ten tests. The reported stripped executable preserves all four program load segments under the same ELF section-header normalization used by the framed release checker. [Verification and build receipts](native-evidence.json)

## Numerical evidence and relocation

| Symbol or data | Relationship to framed ELF |
| --- | --- |
| Integer `sqrtf`, musl `memcpy` and `memset` | Complete text is byte-identical at new addresses. |
| Embedding, matrix-vector product and SiLU | Same-size text differs at 20, 3 and 2 instruction words respectively. All differing bits are direct-call or ADR immediates. The named direct-call targets and internal targets correspond. The ADRs identify the same source-relative panic file, line and column. The compiled absolute build-directory strings differ. |
| RMSNorm | Text grows from 788 to 816 bytes, with additional instructions including an early exit to the square-root routine. |
| Attention | Text grows from 2,344 to 2,348 bytes. Register allocation, transfers and stack layout change. Its entry now reserves 288 bytes instead of 304. |
| Rotary embedding table | All 1,048,576 bytes match the checked source table in a single read-only mapping at the same virtual address in each ELF. |
| Decoder step | Text shrinks from 6,500 to 6,428 bytes and moves from `0xb3dcfc` to `0xb3d97c`. The direct publication call uses a new callee. |

These comparisons identify where an older arithmetic proof can be rebound to new addresses and where the changed code needs fresh verification. The released numerical theorems name the older ELF images. This scoped qualification covers the direct append and the two model comparisons. Subsequent work closes the successful BF16 decoder calculation on this opt-in image. Other compiler spills, complete-session erasure, platform behavior and operator approval remain separate obligations. [Complete decoder proof](COMPLETE-STEP.md) [Symbol and relocation comparison](native_profile.py) · [Historical lifetime](../../proof/model-decoder/KV-LIFETIME.md)

The subsequent candidate-specific verification covers both RMSNorm widths, embedding, matrix multiplication, SiLU, the initial decoder calls and attention's score and value arithmetic. [Numerical qualification](NUMERICAL.md)

The final head-normalization temporary has a separately checked lifetime. On this opt-in ELF, 480 bytes from the last normalized key head survive through the successful decoder return. [Exact interval and scope](HEAD-SCRATCH.md)

## Replay

Use the pinned toolchain and the reconstruction command from the source candidate. For the recorded build the exact working directory was `/tmp/zdr-kv-lifetime/reconstructed`. Rust includes some absolute panic source paths in the executable.

```sh
source scripts/env.sh
experiments/direct-kv/prepare.sh /tmp/zdr-kv-lifetime/reconstructed
export CARGO_TARGET_DIR=/tmp/zdr-kv-lifetime/direct-target
export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER="$(rustc --print sysroot)/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld"
export CC_aarch64_unknown_linux_musl=clang
(cd /tmp/zdr-kv-lifetime/reconstructed && cargo build --manifest-path tee/Cargo.toml \
  --release --offline --locked --jobs 1 --target aarch64-unknown-linux-musl \
  -p confined-nitro --no-default-features --features service --bin nitro-service)
python3 -m pip install capstone==5.0.6
candidate="$CARGO_TARGET_DIR/aarch64-unknown-linux-musl/release/nitro-service"
python3 experiments/direct-kv/check_native.py /path/to/framed/nitro-service "$candidate" --controls
python3 experiments/direct-kv/compare_model.py /path/to/framed/nitro-service "$candidate" /path/to/weights.bf16 \
  --clang clang --lld ld.lld --qemu qemu-aarch64 --cpu max --tokens 17
python3 experiments/direct-kv/compare_model.py /path/to/framed/nitro-service "$candidate" /path/to/weights.bf16 \
  --clang clang --lld ld.lld --qemu qemu-aarch64 --cpu cortex-a53 --tokens 151935
```
