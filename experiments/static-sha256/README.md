# Concrete SHA-256 in the Nitro service

The experiment removes the four Snow hash vtable calls from the real ARM64 service's Noise adapter. The candidate directly calls the existing SHA-256 implementation, closes a 32-byte stack scratch lifetime, and interoperates with the existing client. The production source tree and its ELF-bound proof selectors stay on the baseline. The candidate is applied only in a disposable source tree.

## Replay

Prepare the repository's toolchain and offline TEE Cargo dependencies as for the native-wipe build. The runner needs Rust 1.100.0, the `aarch64-unknown-linux-musl` target, the pinned Verus source under `.tools`, Clang with AArch64 support, and GNU `c++filt` with Rust v0 support. Run from this checkout.

```sh
# Set this on a non-ARM host to also run the ARM64 tests under QEMU.
export CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_RUNNER=qemu-aarch64
experiments/static-sha256/run.sh
```

The runner archives baseline Git commit `3e0d1b273e13c2bdf89dd61f09420a4d40e2971e`, builds the release service, applies [the candidate patch](candidate.patch), then builds the same package, features and target again. It prints its output directory and retains both unstripped ELFs, the patched source, build logs, instruction inventory and test logs. The host tests run even without an ARM64 runner. For existing images, run `python3 experiments/static-sha256/inspect.py BASELINE.elf CANDIDATE.elf`.

## Rebuild either selected service from source

On the Linux proof host with the offline dependencies and ARM64 toolchain described above, start with a new working directory. The following commands build the complete unstripped service from the selected Git revision and the recorded static-SHA patch. The only binary inputs needed are the toolchain and its dependencies. The program checks the SHA-256 of the entire resulting ELF before writing `artifact-receipt.json`.

```sh
source scripts/env.sh
python3 experiments/static-sha256/rebuild_selected.py original /tmp/zdr-original-build
python3 experiments/static-sha256/rebuild_selected.py framed /tmp/zdr-framed-build
```

The artifact is `target/aarch64-unknown-linux-musl/release/nitro-service` under the new directory. The receipt identifies the source revision, patched Git tree, compiler, linker, Cargo lock, build log and full ELF. A fresh Linux rebuild matched both selected executables. Operator approval, the signed release/build observations, and a measured Nitro deployment still require their own evidence. The standard release gate builds the service in its checkout. This reproduction command uses each selected profile’s historical source. [Full-file rebuild receipts](selected-build-evidence.json) · [Rebuild the paired trusted client](../arm64-client/README.md#inspect-or-rebuild) · [Signed release selection](../../tee/RELEASE.md#match-the-signed-release-to-the-arm64-application-proofs)

## Rebuild the service proof executable from another revision

The later clean 49-group gate at `0d334039` used newer proof sources. A fresh ARM64 build from that revision with the same static-SHA patch initially has a different instruction layout. The [gate-source builder](build_gate_framed.py) relinks the same object files after moving `offer::encode` before three preimage functions. It orders those four unwind records by the covered code address, retaining the CIE, code range and unwinding program for each. It checks all four load segments and the hash of the complete stripped file before recording success. The previous service ELF is unnecessary to run the builder.

```sh
source scripts/env.sh
python3 experiments/static-sha256/build_gate_framed.py /absolute/path/to/new-build-directory
```

The resulting 10,034,240-byte stripped executable matches the historical framed image byte for byte. An independent comparison of the two unstripped files also matched every program header and every byte of all four load segments, including 615,864 executable bytes at `0xb05680`. Their full file hashes differ because local symbol and string table order retains each build's compiler metadata. The operator release selector requires the historical full file hash. The comparison links the gate source **with the recorded static-SHA patch and layout** to the framed machine proofs. It provides no operator signature or hardware measurement. [Build evidence](gate-framed-evidence.json) · [Cargo log](gate-framed-cargo.log.gz) · [Linux software gate](../../assurance/evidence/linux-software-gate-0d33403.json)

The service profile produces a stripped ARM64 Linux/musl executable with SHA-256
`2d86906790623a987399e7ee7b9b50dcf0cc455bbe80d19e1fcd873038eee5fb`.
The original unstripped proof image is
`dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d`.
The checker strips both images with the pinned Rust toolchain's LLVM objcopy
and compares the complete files. It also checks that stripping preserves all
program headers and every file-backed load byte outside the three ELF header
fields that locate or count sections.

Run the following with the toolchain and offline dependencies described above,
the original proof ELF and a new output directory.

```sh
experiments/static-sha256/rebuild_service.sh 7f1e12ae8fcd6b9fb33f212842f2c2970d80076e /path/to/original-candidate.elf /tmp/service-profile-build
```

The runner archives the selected Git revision, applies the candidate patch,
records the patched source tree, and builds in a fresh Cargo target. The
[profile](service-profile.json) pins the source-path strings and Rust crate
metadata identifiers observed on the original build. The rustc wrapper
supplies those inputs to the compiler. No binary is copied from the original
build into the rebuilt executable. The output includes both stripped files,
their load-segment receipt, the exact source revision and compiler versions.

The [build evidence](service-profile-evidence.json) identifies the three
source revisions built in empty Cargo targets and the patched source trees
recorded on the two most recent builds.
Each produced the same 10,034,240-byte stripped file, including 615,864 bytes
in the executable segment. On the second rebuilt image QEMU ran 61 X25519,
58 encryption, 58 decryption and 313 rejection cases. A candidate with two
changed panic locations failed the full-file comparison.

The received-frame revision has its own stripped digest. Six bytes changed in
three Rust panic-location records in `boundary/src/effects.rs`. The executable
segment, program headers, other data and the remaining file bytes match the
original. The comparison reconstructs the expected file by changing only the
three recorded line numbers, then checks every byte. All 490 linked X25519
and cipher cases passed on this rebuild. A panic can report a different source
line. [Framing build evidence](framing-profile-evidence.json)

```sh
experiments/static-sha256/rebuild_service.sh 8fa4bc66f97e42e260d6318de1d5e1a1e2bdf611 /path/to/original-candidate.elf /tmp/framing-build --framing-revision
```

The bound artifact is the opt-in service. Operator approval of the EIF, trusted
client binary, hardware measurements and distribution policy require separate
evidence.

## What changes in the candidate

The Linux service constructs its own NSM resolver. RNG, Curve25519 and ChaChaPoly still come from this resolver. For SHA-256, the static constructor holds a boxed concrete value of the same private Snow type that the NSM resolver previously obtained via the default resolver. The general-purpose constructor and model-service API still resolve caller-supplied hashes. The compiler can now specialize the checked Noise core on the concrete hash. The dependency versions, existing SHA implementation, boxed state destructor and Noise scheduling code are unchanged by the patch.

## Linked ARM64 result

Byte offsets are relative to the named function's start. Both builds use the `service` feature with default features disabled.

| Observation | Baseline | Final candidate |
| --- | --- | --- |
| HMAC | 292 bytes. Calls the hash adapter at +84 and +112 | 284 bytes. Calls the concrete adapter at +84 and +112 |
| Hash adapter | 164 bytes. Four register-indirect calls at +60, +80, +96 and +124 | 272 bytes. Four direct calls to reset, input, input and result at +52, +68, +84 and +108 |
| Digest scratch in adapter | Loads the 32-byte result from SP, copies to return storage, then returns without clearing that slot | Copies the result to return storage at +116. Zeroes SP bytes 0 through 31 with consecutive byte stores at +120 through +244 |
| HMAC cleanup | Calls the existing Noise wipe adapter twice, then clears the inner digest | Calls the clear helper on each 64-byte pad at +124 and +136. Clears the 32-byte inner digest at FP−32 through FP−1, with byte stores at +140 through +264 |

A clean replay using rustc 1.100.0 (LLVM 23.1.5) and Debian Clang 19.1.7 produced the following SHA-256 identities. Builds in another checkout produced the same instruction patterns with different whole-image hashes and branch displacements. Bind any new theorem to the specific ELF chosen for verification.

| Replay artifact | SHA-256 |
| --- | --- |
| Baseline ELF | `418b14284285edc0006372fb16e09e070a164375887c4f0446791c6bb75d1fd5` |
| Candidate ELF | `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d` |
| Candidate HMAC words | `9c780fed385cfa94f0855dd266568d60b249d45cacabdfa293e546c79d97b0b7` |
| Candidate adapter words | `acbd296ff9dbb9c1ceb15b7cc20554dd43913ded45cb27f144d41acc232b7209` |

An initial specialization preserved the original move of the temporary hash result. That build inlined both hash calls into HMAC and retained its 32-byte output scratch. The final patch copies the digest to the returned secret, letting the existing zeroizing wrapper drop the scratch. Binding the new Nitro entry point specifically to the NSM resolver also changed LLVM's inlining decision. The final ELF contains direct calls to the shared adapter in the HMAC, handshake read/write, responder builder and handshake `write_empty` symbols.

The concrete reset body is 36 bytes. Input is 220 bytes and directly calls `memcpy` and `sha2::sha256::compress256`. Result is 492 bytes and calls `memset`, the same compression routine, and a slice-bounds panic handler. Compression is 7,880 bytes and has no direct call out, BR, or BLR. The linked `memcpy` and `memset` have no external branches or register-indirect calls. These observations cover the normal hash path. The inventory stops at the panic handler.

## Runtime evidence

All 27 release tests passed on x86-64 Linux and on AArch64 Linux/musl under QEMU 10.0.13. The three candidate tests check the SHA-256 `abc` vector, every input split at selected padding and block boundaries up to 4096 bytes, HMAC/HKDF agreement, and identical full NK handshake and transport bytes for 20 deterministic exchanges with a dynamic client. They also check failed authentication clears the output and prevents reuse. The other 24 tests exercise the existing channel and erasure suite. Tests use deterministic or software entropy. An attested Nitro deployment and model inference were outside this run.

The instruction checker also rejected two edited copies of the candidate ELF when a direct reset call was replaced with BLR and when the first scratch-zeroing store was replaced with NOP.

## Candidate reset theorem

HOL Light replayed the existing reset proof for the exact candidate ELF recorded above. The nine instructions start at `0xb4282c`. The linked ADRP and ADD load the address of the standard SHA-256 IV at `0x202d18`. The preparation script checks the selected ELF digest, extracts the exact 36 instruction bytes from its executable segment, and checks all eight IV words in the read-only segment. It relocates the original proof's constants and expected instruction words. The kernel checks that the resulting theorem has no open hypotheses and runs `check_axioms()`.

Given executable bytes and linked IV in memory, X0 pointing at an object disjoint from the code, and a return address in X30, `CANDIDATE_SHA256_RESET_SUBROUTINE` proves return to X30, initialization of object bytes 0 through 31 to the IV, and zeroing of bytes 32 through 104. Its architectural memory frame permits changes only within those 105 bytes. The ARM model, ELF loader relationship and supplied object pointer remain premises.

The following runs against the recorded digest. Use the pinned HOL Light and s2n-bignum sources and OCaml environment described in the native-wipe instructions. Set `HOLDIR` to the built HOL Light directory and `S2N` to the s2n-bignum directory.

```sh
experiments/static-sha256/replay_reset.sh /path/to/candidate.elf
```

A fresh experiment build may relocate code and data and change the image digest. To instantiate a separate theorem for that build, select its reported digest explicitly by adding `--sha256 YOUR_CANDIDATE_DIGEST`. Each run retains the binding, extracted bytes, generated HOL source, closed theorem output and kernel log. This development replay uses the prebuilt HOL toolchain. The repository's production native-wipe checker has a separate clean-rebuild and provenance procedure.

## HMAC entry-to-return proof

For the selected candidate ELF, `CANDIDATE_SHA256_HMAC_NATIVE` proves normal
return with both 64-byte HMAC pads and the 32-byte intermediate digest zero.
It restores SP, X19, X20, FP and LR. Entry requires the linked instructions
and SHA-256 initialization constants in memory, the boxed SHA object pointer
in the receiver, a Rust slice length below 2⁶³, and the stated alignment,
nonwrapping and disjointness conditions. The nested stack occupies 720 bytes.
Writes are confined to that stack, the 105-byte SHA object and the 32-byte
output. The compiled Linux compression routine uses X18 as scratch, which
the theorem explicitly permits. [Top-level theorem](hmac_sha256_native.ml)

| Component | What the kernel checks |
| --- | --- |
| HMAC and hash adapter | Both direct hash calls, both pad wipes and the return sequence. On each return, the adapter has copied its digest to the destination and cleared its own 32-byte scratch. |
| SHA input | Reset establishes cursor zero. The first input consumes a 64-byte pad and leaves the cursor at zero. The second returns with cursor equal to its length modulo 64. |
| SHA result | For every valid cursor and the actual 32-byte output, one or two real compression calls return. The output length takes the normal branch around the slice-bounds panic. |
| SHA compression | The 7,880-byte routine returns for every block count below 2⁵⁸. The loop advances its input pointer by 64 bytes per iteration. Writes stay within the 32-byte chaining state and the 176-byte compression stack. |
| libc | For every length from 0 through 64 inclusive, the linked memcpy and memset return, preserve the destination pointer, and confine writes to that destination slice. |

A separate [worked execution](entry_example.ml) constructs a state containing
all nine code regions, the real IV and receiver pointer, and nonzero initial
words in both pads and the intermediate digest. It instantiates the general
result with a 120-byte message, which exercises two-block finalization.

The theorem contains one ARM execution judgment. It discharges the behavioral
premises on hash, SHA methods and libc. The value and cleanup theorems below
use the same executable. Deployment initialization and binding this candidate
to an approved enclave measurement remain open.

## SHA-256 compression correctness

For every block count `k < 2⁵⁸`, `CANDIDATE_SHA256_COMPRESS_BLOCKS` proves
that the linked ARM64 routine returns to LR with all eight chaining words equal
to `k` successive applications of the FIPS 180-4 compression function. The
initial state and input bytes are arbitrary. With zero blocks the routine
returns the initial state. The bound ensures that advancing the input pointer
by 64 bytes per iteration reaches the stop address at exactly iteration `k`.
[Multi-block subroutine theorem](compress_blocks.ml)

The proof reads the input span as it stood at entry. At iteration `i`, the
registers hold the chaining state after the first `i` blocks, and X1 points to
block `i`. The proof applies the single-block loop theorem and follows the
native conditional branch back to the loop or through the output stores and
return. The premises require the linked instructions in memory, a
16-byte-aligned stack with 176 bytes available, and the stated memory
separation. The input and chaining-state object may overlap.
[Single-block theorem](compress_digest.ml)

The reference function reads the sixteen input words in big-endian byte
order, expands the message schedule, applies all 64 rounds, and adds the
initial chaining words to the result. The loop-body theorem follows all
1,941 ARM instructions between offsets 60 and 7,824. The enclosing theorem
also checks argument setup, the loop exit, the four paired stores of the eight output words, and the return.
A separate kernel evaluation reproduces the published SHA-256 digest for the
padded `abc` block. [Reference function and example](sha256_spec.ml)
[FIPS 180-4, §6.2.2](https://doi.org/10.6028/NIST.FIPS.180-4)

A second kernel evaluation checks the published 56-byte SHA-256 example. Its
padding spans two blocks, so the second compression depends on the first block's
output.

## SHA-256 streaming and finalization

After reset the object contains the eight standard IV words, a zero block
counter and an empty partial block. At every subsequent input call,
`CANDIDATE_SHA256_INPUT_UPDATE` relates the object to the bytes supplied so
far. It proves the chaining state for every complete block, the block count
held in the 64-bit field, and the exact uncompressed suffix. It covers zero
bytes, a partial append, an exact fill and arbitrarily many subsequent blocks
within the Rust slice limit. The source and writable stack/object regions
satisfy the theorem's explicit separation premises. [Reset](reset_stream.ml)
[Input](stream_update.ml)

`CANDIDATE_SHA256_RESULT_MESSAGE` starts at the linked result function with
a state representing a complete-block prefix and a tail of 0–63 bytes. It
proves normal return, the 32 output bytes in SHA-256 byte order, and reset of
the chaining state, counter and cursor. From 56 bytes through 63 bytes in the
tail, both final compression calls contribute to the digest. The checker binds
the four lane shifts used by the vector stores at `0x200600`. The reference
encodes the low 64 bits of the message bit length. The FIPS byte-message
domain is below 2⁶¹ bytes. [Message and padding specification](sha256_stream_spec.ml)
[Native finalizer](result_digest.ml)

Kernel evaluations from unpadded bytes reproduce the published empty-message
and `abc` digests. Separately, 1,083 reset/input/finalization runs under QEMU
matched Python's SHA-256. Changing the native byte reversal of the length
broke the proof and produced a wrong digest for tails of 55, 56 and 63 bytes.

## HMAC values and cleanup

`CANDIDATE_HMAC_SHA256_VALUE` proves an entry-to-return execution of the
linked HMAC for every 32-byte Noise key and valid input slice. The 32 bytes
at the output pointer equal the reference HMAC of the bytes at entry, with
both native hash calls discharged. Each uses the same adapter, whose first
slice is 64 bytes and whose second slice has arbitrary supported length. The
FIPS inner SHA-256 message includes that 64-byte pad, so the standard HMAC
domain requires `64 + message_bytes < 2^61`. Under the machine's larger
slice bound the theorem gives equality to the reference with its 64-bit
length encoding. [Native hash adapter](hash_native.ml)
[Native HMAC](hmac_native_value.ml)

A separate theorem constructs an inhabited machine state for RFC 4231 case
1, with nonzero initial scratch. It follows the real HMAC to return, producing
all 32 published digest bytes and zeroing both pads and the inner digest.
[Native known-answer execution](hmac_value_example.ml)

The linked HMAC builds both 64-byte pads from every byte of its 32-byte key.
The second call receives the outer pad and the 32-byte result of the first
call. After the second hash returns, the only architectural data loads before
HMAC returns are the two saved-register loads at stack offsets 176 and 160.
Both pads and the inner digest are zero on return. After the adapter copies
the digest from its local slot to the destination, its cleanup reads only
the four saved-register pairs. These are scoped architectural traces through
the two return instructions. [Pad values](hmac_pad_values.ml)
[Cleanup traces](cleanup_trace.ml)

In a separate QEMU run, 142 calls to the linked HMAC matched Python,
including RFC 4231 case 1. Each call began with a nonzero pattern in the
720-byte nested stack. After return the two pads, inner digest and adapter
digest accounted for 192 zero bytes. Three calls with the Noise HKDF input
schedule also reproduced RFC 5869 appendix A.3's published 42 output bytes.

The byte-list HMAC reference starts from SHA-256's standard IV, with the
inner and outer pads constructed from the Noise 32-byte key. Independent
kernel evaluations reproduce RFC 4231 case 1 and the extract result and
42 published expand bytes of RFC 5869 appendix A.3. The writer's native proof covers offsets
204–308, and the reader's covers 208–308. Both prove the two 32-byte outputs
equal Noise HKDF for the incoming chaining key and the 32 DH bytes at that
point. The second expansion consumes the first output followed by byte 2.
The caller, HMAC, hash adapter and SHA instructions all execute inside the
same theorem for each fragment. These fragments start after DH processing.
[HMAC and HKDF reference](hmac_reference.ml) · [Writer](hkdf_write_native.ml) ·
[Reader](hkdf_read_native.ml)

`CANDIDATE_NOISE_SPLIT_NATIVE` covers the entire 600-byte transport
`split` routine. Starting with the incoming chaining key and the role,
it proves the 64 output bytes contain the two reference HKDF keys in the
correct send/receive order. At return, the old 64-byte symmetric state,
the 32-byte pseudorandom key and the 33-byte expansion input are zero.
The linked reader, writer and split together account for all nine direct
calls to this backend's HMAC. Under QEMU, 128 reader fragments, 128 writer
fragments and 128 full split calls matched independently derived keys.
[Complete split theorem](hkdf_split_return.ml)

## X25519 input preparation

The integrated checker also binds the Dalek clamping wrapper and its
Montgomery multiplication target. The composed proof follows the call
through the first 140 multiplication bytes. It establishes the exact
clamped scalar and the peer coordinate's residue modulo 2²⁵⁵ − 19 for every
raw 32-byte input. Every attainable clamped scalar has exactly 32 raw-seed
preimages. The Montgomery ladder and canonical output encoding remain open.
[Native input proof and protocol scope](../../proof/noise-refinement/README.md)

## Replay the integrated proof

Use the Rust, OCaml and HOL prerequisites above. The recorded build used the
checkout path recorded in the [service profile](service-profile.json), the workspace toolchain selected by
`scripts/env.sh`, and the scratch directory shown below. The build runner
requires a new directory. Its default random path can change the linked IV
address. The checker also accepts an existing ELF.

```sh
experiments/static-sha256/run.sh --work-dir /tmp/zdr-static-sha256.2YxDkW
python3 experiments/static-sha256/check_integration.py \
  /tmp/zdr-static-sha256.2YxDkW/candidate.elf \
  --tools /path/to/pinned-native-wipe-tools
```

Use `--fetch` for missing pinned archives. The checker authenticates the upstream
trees, rebuilds the HOL kernel and parser, runs the proof in a new executable,
checks theorem closure and the axiom inventory, and rehashes its inputs and
outputs. The checker accepts a different whole-file identity with `--sha256`
only if the selected symbols, addresses, instructions, IV and lane-shift table match the reviewed
layout. The receipt and logs default to `target/static-sha256-integration/`.
The [replay summary](integration-evidence.json) identifies the ELF, theorem
statements and proof log.

## Linked X25519 and ChaCha20-Poly1305

The companion replay follows the Dalek ladder, field encoding, both ChaCha20 paths,
Poly1305 and Noise's authentication decision in the same ARM64 candidate.
Its proof boundaries, runtime vectors and replay commands are in [PRIMITIVES.md](PRIMITIVES.md).
