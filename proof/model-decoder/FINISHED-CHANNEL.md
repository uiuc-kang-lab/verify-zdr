# Responder split keys in the service worker

On the successful responder path, the service worker installs the two keys produced by the original Noise split in its live channel. If `K` is the chaining key committed by the handshake writer and `(T1,T2) = noise_hkdf_sha256 K []`, the worker stores **T2 for sending and T1 for receiving**. It retains the authenticated first packet, the emitted response, and the cipher object and vtable from the responder's installed provider.

The checker covers both the qualified and framed AArch64 service executables. It re-extracts all 54 symbols, 59 instruction/data snapshots and 20 immutable ranges used by the original reader/writer proof. Both binaries have the same values and virtual addresses. One LLVM-local stage destructor has a different symbol suffix in the framed ELF. Its address, size and instructions match.

## Native path

The symbolic execution starts at `Started::finish` at `0xb0e8b8`, with a 48-byte request and the responder waiting in stage 4. It executes the Rust dispatch wrappers, the stage destructor on the moved-out variants, the linked 396-byte memcpy on each of the seven calls, the result stores and the original RET. A second entry starts in the worker at `0xb05c14` and follows the same machine state through the finish call, its success check, and the 288-byte copy into the worker's channel. The cut ends at `0xb05c50`. The original return registers and stack pointer are checked at the finish return.

| Range in the worker channel at SP + 0x570 | Bytes at the worker cut |
| --- | --- |
| 0–31 | Responder send key T2 |
| 32–63 | Responder receive key T1 |
| 64–127 | Original 64 session bytes from Started + 176 |
| 128–175 | Incoming 48-byte handshake packet |
| 176–223 | Writer's 48-byte response, also returned at worker SP + 0x410 |
| 224–279 | Installed 56-byte provider, including its original cipher object and the vtable address 0xbae4f8 at +264 and +272 |
| 280–283 | Three zero flag bytes and the successful discriminant 1 |

All 288 copied bytes match the finish return. No semantic value is assigned to its four padding bytes at 284–287. The code also checks that the eight bytes at Started + 624 reach the separate return trailer at +288, outside the worker's 288-byte copy.

The checker verifies the original arguments and normal returns at the reader, writer and split. It tracks the reader's peer bytes and updated chaining key/transcript to the writer, the native NSM generation result to the writer, and the writer's final chaining key/transcript to the split. The role argument is zero. Within the RNG adapter, it executes the zero initialization, the indirect call through the genuine NSM vtable slot, and the success path through both 16-byte secret copies and RET. Distinct symbolic input bytes make these transfer equalities hold for every assignment satisfying the call contracts.

## Assumptions and verification boundary

The numerical values at the native cryptographic calls come from the accepted HOL Light reader, writer and split theorems. The successful reader requires a nonzero shared contribution and the correct tag. The responder's fresh private input must also give the writer a nonzero contribution. The checker substitutes these calls' specified results, including the actual first peer bytes and responder split ordering, under their existing code, geometry, live-object and framing hypotheses. It rebinds the physical inputs for both binaries. This bounded caller proof uses an A64 symbolic interpreter with Capstone decoding. The three complete cryptographic computations have their separate kernel proofs. [Reader and writer](../../experiments/static-sha256/noise_handshake_verified.ml) · [Native split](../../experiments/static-sha256/hkdf_split_return.ml)

The incoming Started value owns an installed provider, including the expected RNG vtable at +32 and cipher vtable at +72. The cipher constructor's checked installation stores its object and table in provider +40/+48. This proof traces those slots forward from Started. Construction of that particular Started value before its entry remains an upstream obligation. The NSM fill must return success and supply 32 bytes. Their distribution is outside the caller relation. A nonempty owned allocation requires the normal allocator return with its heap frame. All borrowed buffers, private heap objects, callee scratch and read-only images must satisfy the imported layout conditions. [Cipher installation](../../experiments/static-sha256/cipher_dispatch.ml) · [Responder source](../../tee/boundary/src/noise_nk.rs)

The standalone reader, writer and split value theorems allow broad register clobbers. The supplementary ABI check executes their actual prologues and epilogues on symbolic integer callee-saved registers. It checks all 353, 206 and 102 direct body store instructions respectively, and verifies that their address bases and lengths protect the spill slots. Their nested subcalls must return under their ordinary ABI and designated output/scratch footprints. At the enclosing call boundaries, the checker invalidates caller-saved scalar registers, all SIMD registers, flags and memory below the current SP. The open and seal value relation for nonempty application ciphertext is a separate obligation.

## Reproduce

With the repository's Capstone 5.0.6 dependency installed, pass the two qualified service binaries in this order.

```sh
python proof/model-decoder/check_finished_channel.py \
  /path/to/qualified/nitro-service /path/to/framed/nitro-service \
  --output /tmp/finished-channel-evidence.json
cmp /tmp/finished-channel-evidence.json proof/model-decoder/finished-channel-evidence.json
```

Each ELF passes 32 finish cases covering all 16 result address residues and both zero and arbitrary nonzero owned capacity, plus two worker executions using its real stack offsets. The finish paths take 915 or 919 interpreter steps, including the imported call transitions. Ten instruction mutations per ELF are rejected at their intended checks. They cover the NSM request length, split role, final chaining-key order, send-key source, vtable provenance, emitted record, result tag, saved stack/register values and worker copy size. [Recorded evidence](finished-channel-evidence.json)
