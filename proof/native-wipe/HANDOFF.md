# HMAC caller proof checkpoint

HOL proves both 64-byte pads zero from entry to normal return of the linked
292-byte HMAC caller, conditional on the two hash calls. Replay this result
with `--hmac-entry-contract`. The production hash contract and the separate
no-later-read trace remain open.

## Objective

Prove the actual compiled `noise_nk::hmac` caller from function entry through
normal return: it establishes both wipe calls' ABI/memory preconditions, both
64-byte pad regions are zero at return, and neither is read after clearing before
frame release. Compose the existing `clear_bytes.ml` ARM/HOL results. Native hash
domain, termination and memory/ABI frame contracts remain explicit unresolved
dependencies. Do not add axioms, admit goals, assume entry at the cleanup block
as the whole-caller result, or describe conditional coverage as a full application
proof.

## Checkpoint status

- `elf.py` now has `extract_hmac(data)` beside the existing extraction API. It
  binds all 292 caller bytes, exact relative offsets and four BL destinations,
  source-symbol identity, mappings, aliases and duplicate symbols. The actual
  HMAC symbol is local `STT_FUNC`; the hash/helper/adapter symbols are global.
- The 164-byte native hash adapter is recorded with `proved: false`. Its bytes
  are dependencies, not certified instructions.
- `HMAC_FIRST_HASH_CALL` executes the prologue from entry, establishes the
  saved-register slots, and supplies the inner pad, input and digest result
  pointer. `HMAC_SECOND_HASH_CALL` starts on first-hash return with SP, FP,
  X19 and X20 preserved. It supplies the outer pad, digest and output pointer.
- `HMAC_INNER_WIPE_CALL` and `HMAC_OUTER_WIPE_CALL` establish each slice
  address, 64-byte length, receiver, BL destination and return address.
- `HMAC_EPILOGUE_ACCESSES` starts after the second wipe with the FP, aligned
  SP, saved LR and code-separation hypotheses. It proves return to LR and
  stack release. Architectural loads are confined to saved-register bytes
  160–191 and stores to digest bytes 128–159. The frame permits writes only
  within the digest. This suffices to preserve already-zero pads from +148.
- `HMAC_INNER_WIPE_ZERO` and `HMAC_OUTER_WIPE_ZERO` compose each BL with
  the actual adapter/helper zeroing theorem. The caller-side frame permits
  X30 to change because BL writes the link register. `HMAC_POSTHASH_PADS_ZERO`
  sequences both results and the epilogue. From +116, it returns to the saved
  LR with SP released and both 64-byte pads zero. Its entry requires aligned,
  nonwrapping stack space, disjoint loaded code, SP/FP, receiver and saved LR.
- `HMAC_POSTHASH_RESTORE_PADS_ZERO` also carries saved X19, X20, FP and LR
  through both wipes and the epilogue. The older post-hash theorem follows
  by weakening its postcondition.
- [`HMAC_SUBROUTINE_PADS_ZERO`](hmac_entry.ml) composes both native call
  sites and the cleanup. Its entry requires aligned stack space, the recorded
  code and disjoint regions, plus membership in the hash domain `H`. The
  domain must survive caller-local register and stack changes. Each of the
  two actual hash argument tuples must return normally, re-establish `H`
  and obey the ABI frame, with writes confined to its destination, private
  stack and hash-state regions. The caller then returns to its incoming LR,
  restores X19, X20, FP, LR and SP, and leaves both pads zero. It requires
  no assumption about the value of the digest or initial pad contents.
- `--caller-lemmas-only` requests 12 helper, adapter and local caller
  theorems. `--hmac-entry-contract` includes the entry-to-return theorem
  for a total of 13. Default acceptance additionally requires the
  `HMAC_CLEANUP_SUFFIX_SAFE` trace theorem.

### Checking the caller premises

The [development witness](diagnostics/ret_hash.ml) loads after `hmac_entry.ml`
in the same HOL session. It places a single ARM64 `RET` at the hash address
and uses the extracted caller and wipe bytes. `WITNESS_HMAC_INSTANCE`
discharges both hash contracts, domain stability and address separation.
`WITNESS_HMAC_NONEMPTY` exhibits a single initial machine state with every
required register and code image. This checks that the premises admit an
execution. The synthetic callee computes no digest. Production still needs
its own domain and callee proof.

A separate development mutation enlarged the hash write frame by the
saved LR slot at `sp+168`. The proof stopped on first-hash return at the
required equality between that slot and the caller's original LR.

## Actual compiled layout

The historical default service SHA256 is
`a4715b85d26fcd911f3aab11631a16e074234b09ec1f8454b70faeec3fdd0cba`.
Rebuild it from source; local `target/` files are not included in Git.

HMAC is 292 bytes (73 instructions), at `0xb09264` in that artifact. Relative
targets from its entry are helper `225704`, wipe adapter `228848`, native hash
`228208`. Hash BL instructions are at offsets 84 and 112; wipe BL instructions
at offsets 128 and 144. On the fresh Linux-host cross-build (ELF SHA256
`d9533e8f5cb17af4d9a3c3b3c18bb5847e57b85b37e3fc247526f99e22fca662`)
the helper, wipe and hash offsets are 229260, 232404 and 231764. The four
BL displacements account for every changed caller byte. Both the extractor
and HOL word binding select one complete reviewed layout. Use extraction, not these historical absolute addresses,
as acceptance evidence.

The caller allocates 192 bytes: inner pad `[SP,SP+64)`, outer pad
`[SP+64,SP+128)`, intermediate digest `[SP+128,SP+160)`, saved FP/LR at
`[SP+160,SP+176)`, X20/X19 at `[SP+176,SP+192)`. After the two wipe calls,
32 inline `STURB` zero stores clear the digest, then registers restore and RET.
Do not claim a digest theorem unless it is actually included and replayed.

The actual Rust ABI is X0=result pointer, X1=Primitives receiver, X2=key pointer,
X3=data pointer, X4=data length. Native hash ABI is X0=receiver, X1=left pointer,
X2=left length, X3=right pointer, X4=right length, X8=result pointer. The first
hash writes the stack digest; the second writes the caller-supplied result.

The hash adapter has a separate 112-byte stack frame and four dynamic calls.
Its local result, SIMD/register copies and heap state are not established erased
by the caller proof. Native hash output correctness is unnecessary for the pad
cleanup theorem but remains a cryptographic application-proof obligation.

### Concrete hash-domain obligation on the Linux build

The service constructs `NsmResolver` in `tee/nitro/src/bin/service.rs`.
Its SHA selection delegates to Snow's `DefaultResolver`.
`Primitives::new` in `tee/src/noise.rs` requests SHA256 and checks the name,
digest length and block length. The native proof must connect that successful
construction to the receiver used by HMAC.

In the Linux ELF identified above, the hash adapter loads the object and
vtable pointers from receiver offsets 32 and 40. The candidate SHA256 table at
`0xbadc28` has object size 112 and alignment 8. Its slots at offsets 48, 56
and 64 contain the symbol addresses for `HashSHA256::reset` (0xb420c4),
`input` (0xb41fe8) and `result` (0xb420e8). The four indirect calls use
these slots in the order reset, input, input, result. These are inspected ELF
facts. The domain proof must establish this receiver/table pairing at runtime,
a live hash object, bounded input slices, and nonaliasing with the caller
frame, result and code. It must also establish that the first call leaves the
domain valid for the second.

### Linked resolver and hash proofs

Run the authenticated checker with `--hash-dispatch` to replay
[`hash_adapter.ml`](hash_adapter.ml) alongside the twelve caller and cleanup
theorems. This mode selects the Linux link layout described above. It validates
the constructor's zero choice byte in read-only data, the NSM hash-method slot
and SHA256 table in file-backed GNU_RELRO, the concrete method symbols and
the eight SHA-256 initialization words in read-only data. Runtime immutability
and the loader's mapping of the approved image remain premises.

| Code | What the ARM theorem establishes | Required entry state |
| --- | --- | --- |
| Constructor and NSM resolver | The request loads the NSM hash target and supplies the address of the zero tag. The NSM tail branch reaches Snow's resolver. | Successful DH resolution and the deployed NSM resolver table in X19. |
| Default resolver | Tag zero selects the SHA256 allocation path. The allocator call requests 112 bytes aligned to 8. On successful allocation the method initializes the object and returns its pointer with the SHA256 table. | The shim and allocator must return with the required stack frame and fresh writable object. |
| Constructor success path | It captures the returned pair in X26/X27. The success block stores that pair at receiver offsets 32/40. | Successful checks and preservation of the pair through intervening calls. |
| Native hash adapter | Its entry saves the caller's register values. Four setup segments establish the target register and arguments at the reset, left-input, right-input and result BLRs. | Live receiver, correct table contents, valid slices and preservation across the dynamic methods. |
| SHA256 reset | The exact 36-byte method returns, initializes the first 32 bytes to the eight standard SHA-256 words, and zeros object bytes 32 through 104. The frame permits writes only within those 105 bytes. | Linked initialization constants and a writable object disjoint from reset code. |
| Hash return | The adapter copies the 32-byte method result to the output and restores X19–X26, FP, LR and SP. The same digest remains in the released adapter frame. | Saved slots intact after the final method, aligned SP, output disjoint from the frame and code. |

The pinned ARM decoder does not implement BLR. The four dispatch proofs stop
on the actual BLR instructions. Their positions and encodings are bound to the
full 164-byte adapter. No theorem substitutes a direct branch for a BLR.
Applying the conditional caller theorem to the production receiver still
requires the normal-return and frame contract of the composed hash invocation.

The next native step is to qualify register-indirect branch semantics for the
pinned model, then compose the actual reset, input (twice) and result methods.
The concrete input and result implementations still need termination and memory
frames, including deeper SHA calls. To close the initialization side, connect
the NSM table supplied by `LinuxPlatform::session` to the constructor's X19
and carry the returned pair across all intervening validation calls to HMAC.
The inspected service instruction at 0xb0df10 materializes the NSM table in X4
before the call to `serve_model`; that observation is outside the theorem set.

## Proof and acceptance work remaining

1. Discharge the premises in [the caller theorem](hmac_entry.ml) for the
   production hash. Define `H` over the initialized receiver and loaded code,
   establish membership at HMAC entry, prove stability under the stated
   caller frame and prove the two native calls re-establish it. Identify the
   private stack and state footprints and prove their separation. An empty
   domain gives no deployment evidence.
2. Carry the modeled access trace from +116 through both calls and RET.
   The individual wipe event theorem has an unrestricted final state frame.
   Strengthen or pair its trace result with register and memory preservation
   before composing it with the next call and `HMAC_EPILOGUE_ACCESSES`.
   In a separate development replay, the existing
   `CLEAR_BYTES_SUBROUTINE_SAFE` proof script also closed with its final frame
   strengthened to `MAYCHANGE [PC; X0; X1] ,, MAYCHANGE SOME_FLAGS ,,
   MAYCHANGE [events] ,, MAYCHANGE [memory :> bytes(z,n)]`. Carry that frame
   through the adapter. This experiment is outside the accepted theorem set.
   The normal-return zeroing theorem alone leaves intervening reads open.
   Hash-call event traces remain outside this result.
3. Replay the default acceptance mode once the trace theorem closes. Bind
   that result to its exact ELF and proof inputs, and use a separate receipt for
   any future proof that discharges the production hash contract.

## Cloud setup

Use Python 3.12+, Rust 1.100.0 with `aarch64-unknown-linux-musl`, offline Cargo
dependencies, and OCaml 4.14.2/Camlp5/Zarith/GMP. See
[the existing replay instructions](../crypto-reuse/curves/README.md#run) and
[native cleanup instructions](README.md). A Linux x86 host can replay the ARM
semantics; cross-compile the target, never execute its ELF as a host program.

The pinned s2n-bignum revision is
`3ab28d28cda13171b41b572cb97091d9737810b9`; HOL Light is
`096417cac706ff0818f739bbc19f2ed499e43283`. Authenticate archives using the
repository lock. Fresh acceptance must rebuild the kernel/parser and proof;
cached development modules cannot substitute.

```sh
python3 -m unittest discover -s proof/native-wipe -p 'test_*.py'
python3 -m unittest discover -s tee/release -p 'test_*.py'
python3 proof/native-wipe/check.py --fetch --hmac-entry-contract \
  --tools /tmp/zdr-native-hmac-tools --output target/native-hmac
python3 assurance/check.py --self-test
```

Use an isolated static `libgmp.a` via `--gmp-archive` if necessary; do not
reintroduce global library-path injection into acceptance. Configure the pinned
Rust/OCaml environments first. Source/build dependencies may require network
bootstrap before the offline build. Resource failure is not theorem acceptance.
