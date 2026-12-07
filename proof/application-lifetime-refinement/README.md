# Ordinary worker teardown and the public stream observer

On both selected ARM64 service images, a normal return from the protocol reaches decoder reset, workspace destruction and a call to Linux `close` on the original accepted connection. This order holds when the protocol succeeds and when it returns an error. The public observer marks a peer EOF only when a read requesting at least one byte actually returns zero on that logical connection. A worker status or successful close return can precede queued data or a later read error. [Machine and observer evidence](evidence.json)

| Selected service image | ELF SHA-256 |
| --- | --- |
| Original | `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d` |
| Framed | `d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded` |

## Native join

| Native boundary | Checked effect on ordinary execution |
| --- | --- |
| Accept and protocol return | The accepted nonnegative FD reaches the connected stream at session SP + `0x10298`. Its borrow is used for the response writer and receipt reader when those cuts are reached. The sole normal protocol RET, `0xb05bac`, restores session SP, X19–X29 including the stream base X24, and resumes at `0xb0d380`. The caller branches on its actual result there. |
| Decoder and workspace | Success calls reset at `0xb0d434` and workspace drop at `0xb0d440`. Error calls them at `0xb0d3fc` and `0xb0d408`. Both pass the same owners at session SP + `0x10350` and `0x102a0`. Reset requests zero over `229376 × C` cache bytes for capacities 1 through 2048 and 69,632 activation bytes. The bulk-zero analysis checks both SIMD and DC ZVA routes. Workspace drops all seven vectors and zeroes their allocated capacity before each deallocation, including unused tails. |
| Connected close | Both `0xb0d448` (success) and `0xb0d414` (error) pass the FD loaded from the original stream slot. An independent later close takes its operand from the executable-file slot. AIO cleanup, when needed, returns the connected descriptor. With cancellation disabled or enabled without a pending cancellation, musl issues AArch64 syscall 57 with that FD. Both ordinary syscall returns carry the raw result to `0xb8fbf8`. The close wrapper maps the low-word `-EINTR` to zero, then applies `__syscall_ret`. The worker discards the close result. |
| Session and controller return | Both paths drop the authenticated artifact and NSM after the connected close. Two combinations of optional cleanup guards on success and sixteen on error reach session RET `0xb0cebc` with the incoming return address. Success yields session Boolean 1 and controller status 0. Error yields Boolean 0 and status 1. The controller proof also checks the one-worker supervisor's wait, poweroff and permanent park if poweroff returns. |

The native checks assume valid AAPCS64 frames, writable nonwrapping owner storage and the source ownership/separation contracts of ordinarily returning callees. Across all 408 instructions on paths to the protocol RET, 48 direct store sites stay in its private stack frame. Four byte-zero store sites use owned-buffer pointers whose separation from the caller frame is a premise. There are 42 protocol call sites under callee memory contracts. On the error arm the fresh eight-byte allocation and boxed error destructor must return normally. Tracker identity requires the process FD to keep designating this connection until close. The kernel's descriptor, read, cancellation and vsock delivery semantics remain external. Bulk zeroing assumes valid normal memory and the qualified DC ZVA capability semantics. [Accepted connection](../model-decoder/ACCEPTED-SOCKET.md) · [Owner wipe domains](../model-decoder/KV-LIFETIME.md) · [Controller](../machine/lifecycle/README.md)

## Trace and finite-law result

The executable Verus adapter retains the complete public read or other event, including its annotation. Its terminal test uses the logical connection cookie, requested length and actual signed return value. It applies the existing stopped observer with the supplied public stopping rule and its seed. `terminal_witness` exhibits an actual matched read in the original trace whenever the observer ends on EOF. `cleanup_interval` proves that any interval of private milestones can occur between an arbitrary public prefix and suffix without changing the cut. While a close is outstanding, public effects may interleave and remain in order. If timing, shutdown status or any other effect is available to this observer, the reporter must include it among the public events. [Executable adapter and proofs](observer.rs)

The joint-application specialization retains every public prelude item, each round's complete environment-to-host signal and its public feedback. Private reply deliveries are excluded by the application's existing host projection. `complete_round` proves the signal and feedback are recoverable from a translated round. `shutdown_bound` carries an existing finite-ticket difference bound C at mass W to every test of the revealed rule seed and stopped teardown observation, at the same C and W. The premise covers the joint seed and complete public baseline, including all applicable public signals. For each arm, each positive-weight runtime must supply the same next public observation, or the same absence, as its baseline until its stopping decision. Concrete deployment capture, those two live marginals and a numerical cryptographic cost remain open. [Joint transport](transport.rs) · [Underlying finite law](../ideal-attestation/stopped_public_observer.md)

The 36 internal traces extracted from the selected machine paths run through the compiled observer. Independent local Linux socket-pair checks exercise a positive-length read of queued public bytes after a first close, a duplicated FD delaying EOF, a zero-length read, a foreign connection's EOF, EAGAIN, an expressly published status, and early stopping. A Unix-domain socket fixture supplies deterministic Linux examples. VSOCK peer behavior and delivery on a particular enclave require their own evidence.

Architectural owner stores establish the stated intervals and timings. At worker return, freed memory, retired stack frames, registers, allocator or kernel copies can still contain residuals. The older selected decoder's 8,168-byte retired-stack finding remains qualified at its original cuts. Earlier failure, unwind, cancellation, abrupt termination, disposal, physical erasure and resistance to off-interface observation need separate evidence. In the v1 model protected residuals can remain in a live epoch until platform disposal. [Lifecycle contract](../../tee/boundary/src/lifecycle.rs) · [Security experiment](../../assurance/security-experiment.md)

## Replay

Use the selected service ELFs, Linux, Python 3.12 with the repository's native proof dependencies including Capstone 5.0.6 and `triton-library==1.0.0rc4` built with Z3 and Bitwuzla. The recorded Verus release uses Rust 1.100.0 and bundled Z3 4.16.0. Use its matching `rustc` for the executable fixture. The checker writes scratch files to the temporary directory and its complete receipt to standard output.

```sh
python3 proof/application-lifetime-refinement/check.py \
  --elf "$ORIGINAL_SERVICE_ELF" --elf "$FRAMED_SERVICE_ELF" \
  --z3 "$VERUS_DIR/z3" --verus "$VERUS_DIR/verus" --rustc rustc \
  > /tmp/application-lifetime.json
cmp /tmp/application-lifetime.json proof/application-lifetime-refinement/evidence.json
```

The native proof uses Capstone-based call-graph and must-value analysis, SMT for owner and musl paths, and Triton with two solvers for the syscall-return and errno edges. One guarded `CCMN` instruction uses its decoded ARM fallback rule after proving NE false because X19 is 57. Both full Verus baselines run with `--no-cheating`. The smaller baseline verifies the compiled watcher and adapter. The larger baseline also verifies the finite oracle, joint environment and stopped-law parent articles. Their counts overlap. Semantic controls alter disposable instruction arrays or source copies and replay the affected property. [Replay driver](check.py) · [Native cleanup proof](native.py) · [Public Linux fixture](public_fixture.rs)
