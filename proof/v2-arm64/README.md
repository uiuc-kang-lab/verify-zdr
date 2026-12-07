# ARM64 client and offer-verifier functionality

The ordinary client from `d05607e` made two successful local requests to
the x86-64 Nitro development service, with the client running under
`qemu-aarch64`. The first recorded the public handshake offer. An ARM64
verifier built with the matching parser accepted it through the release
wrapper at capture time. Supplying a different challenge, advancing the
clock one hour or changing the signature each produced a refusal. The second
run used the ordinary one-use relay directly. Both runs used a non-debug
enclave, two vCPUs, 5 GiB and the public arithmetic prompt. [Hardware result](../../tee/nitro/README.md#local-client-hardware-test)

| Development artifact | SHA-256 |
| --- | --- |
| ARM64 client | `bd93ed4e2708748e61ffcb55ec767df8a203c7a731226e7c3b6e0ca2abd061fa` |
| ARM64 packaged verifier | `ac7b87bed2b7698737201bfbe2c34093078d10c29e33d6a228655c8365b4be74` |
| Captured offer | `6ea121ea44dd9e58d0a6c79ec5ac0f66e893e31037f28ef2a8e63eac2a529931` |
| Client policy for this x86-64 image | `0fe6cb06f896db0d5b5dffd2251670ac627006dea8caec03a499c8eceb02b609` |

### Receipt on the authenticated client connection

On 2026-12-01 the revised ARM64 client ran under QEMU against the non-debug x86-64 development enclave. The observer matched the accepted loopback connection to an open socket of the client process. It checked ownership again before forwarding the offer, the second Noise message and the encrypted response on that same connection. The client received the exact public prompt `What is 2 + 2?` without a trailing newline, returned `2 + 2 = 4.` and exited successfully. The development relay also exited successfully.

The observer recorded seven frames and 22 returned TCP calls. The client's 32-byte receipt equaled an independently computed SHA-256 digest of the observed 36-byte response ciphertext. Offline replay checked each transferred byte and reran the pinned ARM64 offer verifier against the recorded challenge and policy throughout the possible client verification interval. The observer, emulator and enclave parent shared one development machine. This run covers one completed connection. General scheduling, native ARM64 service execution and an independent release witness remain open. The repository contains the capture digest and checked result. The raw session archive is retained on the development host. [Collector and replay](local_receipt.py) · [Checked result](local-receipt.json)

A second session tested the two-token response-length observer. The revised ARM64 client ran under QEMU and submitted `hello` over loopback to the x86 Nitro development service. It returned `Hello!`. The request and response ciphertexts were 38 and 32 bytes. The four-byte response header was `00 00 00 20`, and the 32-byte receipt matched SHA-256 of the observed response ciphertext. An offline replay checked the recorded connection, all seven frames and the offer. One completed development session establishes a reachable result. The release probability of reaching that result still needs a law for starts, scheduling and failures. [Two-token replay](two_token_session.py) · [Session and development launch](two-token-session.json)

A prospective follow-up fixed three new enclave starts before collection. All three returned a four-byte header announcing 32 ciphertext bytes and a matching receipt. In all three traces, observer call 16 requested four bytes from the upstream relay and returned the entire header in that single call. Each used a distinct enclave launch, the host restored its memory reservation after each run, and all three archived sessions passed offline replay. The stock comparison’s conditional ceiling is 578/65,536 per designated read. If that ceiling applies after every earlier trial, the probability that it passes all three reads is at most 0.0000687%. These observations concern the fixed development procedure. Applying a numerical security bound to the release still requires its setup and failure law and the correspondence between its public read and the game read. [Predeclared procedure](two-token-campaign.md) · [Campaign results](two-token-campaign-evidence.json) · [Offline checker](check_two_token_campaign.py)

The commands below capture and replay the arithmetic session. For the two-token session, use `two_token_session.py` with the same arguments and a fresh archive path. Capture needs a running local development relay. Replay uses the archived session, verifier and policy.

```sh
python3 -B proof/v2-arm64/local_receipt.py "$archive" --emulator qemu-aarch64 \
    --client "$client" --verifier "$verifier" --policy "$policy" --relay-port "$port"
python3 -B proof/v2-arm64/local_receipt.py "$archive" --emulator qemu-aarch64 \
    --verifier "$verifier" --policy "$policy"
```

### Request on the authenticated client connection

The archived stock ARM64 client starts with SHA-256 `4c470499` and the revised client used for the local Nitro session starts with `bd93ed4e`. Both executables now have checked request paths from a successful authenticated connect and Noise Split. Each client retains its own socket while reading the prompt, passes that session’s sending key, zero nonce and empty associated data to the request seal, and uses the returned ciphertext for its header and body writes. On the revised ELF, Z3 and Bitwuzla checked all 47 request case families from the stock proof, covering 21,092 symbolic conditions. These checks retain the stock proof’s requirements on the returned channel, provider call, memory and Linux I/O. [Stock request handoff](../model-decoder/client_transport_handoff.md) · [Revised request checker](request_handoff.py) · [Checked result](request-handoff.json)

The existing authenticated development session supplies an observation on that revised client. The relay read the header `0000002f` and 47 ciphertext bytes from its client connection, then forwarded the 51-byte frame upstream. The capture identified the client’s socket before forwarding the offer, second flight and encrypted response. The recorded counts belong to the relay. A claim about the enclave worker’s read or decryption needs evidence from that worker or a proved transfer to its receive operation. The archived stock client still requires an actual eligible report in an encoding it accepts.

From the repository root, provide the two ELF files, GNU `nm`, and the Triton 1.0.0rc4 Python environment with Z3 and Bitwuzla. With the retained local session the following reproduces the complete record. Omitting `--archive` reproduces the binary results alone.

```bash
python3 -B proof/v2-arm64/request_handoff.py "$stock" "$revised" --archive "$archive" > /tmp/request-handoff.json
cmp /tmp/request-handoff.json proof/v2-arm64/request-handoff.json
```

### Numerical result of the request seal

For each of the 61,441 admitted plaintext lengths (9 through 61,449 bytes), the revised client’s linked request seal computes the RFC 8439 ciphertext and 16-byte tag under its established sending key, nonce zero and empty associated data. The caller proof above supplies the serialized request and its channel. The seal still requires live disjoint buffers with sufficient capacity, an aligned live stack and the ordinary returns covered by the linked arithmetic and copy proofs. Socket transmission begins after this result.

The checker accounts for all 17 changed instructions in the four affected routines and verifies the unchanged instruction ranges used by the arithmetic proofs. Z3 and Bitwuzla agree on all 92 Snow and authenticated-encryption queries, including 22 reachable cases and 70 unsatisfiable counterexample queries. A separate replay of 69 machine traces covers all 64 stream tail lengths and 12,014 symbolic conditions. Both runs use the same eight archived HOL statements. [Original numerical statement](../model-decoder/client_request_seal.md) · [Revised seal checker](request_seal.py) · [Verified provider record](request-seal.json)

```bash
python3 -B proof/v2-arm64/request_seal.py "$stock" "$revised" > /tmp/request-seal.json
cmp /tmp/request-seal.json proof/v2-arm64/request-seal.json
```

### Response reads and authenticated-open arguments

The revised ARM64 client now passes the remaining 35 case families in the archived transport handoff, with 11,635 symbolic conditions checked by Z3 and Bitwuzla. The four-byte header and ciphertext reads use the connected descriptor and the exact remaining buffer after partial progress. The checks cover interrupted reads, zero returns, other I/O errors, and accepted and rejected frame lengths. At a complete eligible frame, the client supplies that ciphertext, the retained receiving key T2, nonce zero and empty associated data to its open function. It preserves the original request ID for the subsequent response check. This result reaches the call boundary. The provider checks below continue from that boundary. [Revised response handoff](response_handoff.py) · [Checked cases](response-handoff.json)

```bash
python3 -B proof/v2-arm64/response_handoff.py "$stock" "$revised" > /tmp/response-handoff.json
cmp /tmp/response-handoff.json proof/v2-arm64/response-handoff.json
```

### Response authentication paths

Z3 and Bitwuzla checked 16,630 symbolic conditions across 87 paths in the revised executable. The checks cover both tag verdicts, the Poly1305 block loop and its 16 possible remainders, and the ChaCha20 payload loop and its 64 possible remainders. These paths rely on the numerical contracts of the operations they call. Two client-specific HOL Light statements in the stock proof bind the complete instruction arrays of functions that changed in the revised ELF. The revised kernel replay below discharges those changed-code premises. [Original composition](../model-decoder/client_response_open.md) · [Revised path checker](response_open_paths.py) · [Verification record](response-open-paths.json)

```bash
python3 -B proof/v2-arm64/response_open_paths.py "$stock" "$revised" > /tmp/response-open-paths.json
cmp /tmp/response-open-paths.json proof/v2-arm64/response-open-paths.json
```

For the two affected kernel statements, a paired symbolic replay checked the actual execution in both ELF files on separate live buffers outside the code image. The key schedule executed the same 1,247 instructions and read the same ChaCha constant. The equal-tag and different-tag paths executed the same 194 and 190 instructions respectively. The checks cover effective memory accesses, the selected exit, call arguments and preserved state. The original kernel statements require the complete stock instruction arrays. The subsequent HOL Light replay checks the complete revised arrays. [Paired checker](open_slices.py) · [Execution and scope](open-slices.json)

HOL Light derived both affected statements for the revised ELF. One proves the native receive-key schedule, the other proves that exactly a matching tag routes the ciphertext to the payload stream. The full kernel run checked its axioms and emitted both closed statements. Their printed conclusions match the stock statements, and their code definitions are bound to the revised executable. The remaining six arithmetic and copy imports use identical machine-code inputs or are purely mathematical. Combined with the 87 checked paths, this establishes RFC 8439 response opening for all 61,441 admitted frame lengths under the original memory and ordinary-call preconditions. The client uses its receiving key, nonce zero and empty associated data. [Revised kernel article](open_kernel.py) · [Kernel transcript](open-kernel.log.gz) · [Composition checker](response_open.py) · [Numerical evidence](response-open.json)

```bash
python3 -B proof/v2-arm64/response_open.py "$stock" "$revised" > /tmp/response-open.json
cmp /tmp/response-open.json proof/v2-arm64/response-open.json
```

For a fresh kernel replay, use the pinned HOL Light and s2n-bignum sources, the repository’s ARM model patch and an empty output directory. The archived receipt retains the original build paths. The comparison checks the new run’s theorem statements, generated article, binary inputs and upstream source inventories. The successful Linux run used OCaml 4.14.2, Camlp5 8.02.01 and a 64 MiB process stack. [Pinned source and OCaml setup](../crypto-reuse/curves/README.md)

```bash
python3 -B proof/v2-arm64/open_kernel.py "$revised" --tools "$hol_tools" --output "$new_workdir"
python3 -B proof/v2-arm64/response_open.py "$stock" "$revised" \
  --compare-kernel-receipt "$new_workdir/receipt.json" --compare-kernel-log "$new_workdir"/proof-*/kernel.log \
  > /tmp/response-open-independent.json
cmp /tmp/response-open-independent.json proof/v2-arm64/response-open.json
```

The revised response method also passed 924 offline checks against RFC 8439. Each of two QEMU CPU profiles ran 77 message lengths, including both endpoints and all 64 stream remainders. The test checked the plaintext for a valid response and the output bytes for each of five rejection cases. It also checked both output canaries and the cleared cipher key on every return. The fixture calls the revised client’s linked method directly. [Vector checker](response_open_vectors.py) · [Reproduction record](response-open-vectors.json)

```bash
python3 -B proof/v2-arm64/response_open_vectors.py "$revised" --clang "$clang" --lld "$lld" --qemu "$qemu" > /tmp/response-open-vectors.json
cmp /tmp/response-open-vectors.json proof/v2-arm64/response-open-vectors.json
```

### Private response decision and public receipt

The revised client attempts a receipt only after the authenticated plaintext has the expected length, record type, request ID and permitted status and body. A valid error status with an empty body also gets a receipt. The 19 checked decision cases cover both receipt-write outcomes, every mismatching ID position, and the private returns for a bad tag, length or record. A separate check traces the expected ID and receive key back to the outstanding request. The two solvers checked 3,053 decision conditions and 441 ownership conditions. The proof assumes the specified return of the open operation and ordinary cleanup. [Revised decision checker](response_decision.py) · [Decision evidence](response-decision.json) · [Receipt write semantics](../receipt-native-cuts/README.md)

For every admitted encrypted frame length from 26 through 61,466 bytes, the revised hash wrapper computes SHA-256 over the ciphertext and its tag. The two changed branch instructions select the relocated copy and zeroing routines. Their full machine code, the compression routine and the standard initialization vector match the original proof. Z3 and Bitwuzla checked the wrapper’s calls, padding and digest serialization across all 102 reachable padding cases and 16,553 symbolic conditions. This uses the original arithmetic contracts and requires a stable input buffer, disjoint output and live stack. [Revised digest checker](response_digest.py) · [Digest evidence](response-digest.json) · [Numerical contracts](../model-decoder/response_digest.md)

```bash
python3 -B proof/v2-arm64/response_decision.py "$stock" "$revised" > /tmp/response-decision.json
cmp /tmp/response-decision.json proof/v2-arm64/response-decision.json
python3 -B proof/v2-arm64/response_digest.py "$stock" "$revised" > /tmp/response-digest.json
cmp /tmp/response-digest.json proof/v2-arm64/response-digest.json
```

### Private output on the trusted client

At the successful private effect return, the revised protocol wrapper passes the validated plaintext extent to its fresh allocation and copy, then publishes the resulting owned descriptor and status in the caller’s result slot. Starting at the ordinary successful protocol return, the CLI borrows the body after the ten-byte record header. Only status zero reaches stdout acquisition. A valid nonzero status takes the error path even though it caused a public receipt. After output, either ordinary return path passes the same response descriptor to its destructor, assuming successful allocation when boxing an error.

The native write loop supplies the current body suffix to the cloned stdout descriptor. Bounded positive progress advances the cursor, an interruption preserves it, and a zero return or write error ends the loop. The checks include empty output and descriptor-cloning failure. They assume the documented allocation, copy and I/O return contracts. The cleanup proof below carries the result through the intervening inlined loops to the protocol return. [CLI checker](response_output.py) · [Checked cases](response-output.json) · [Source output contract](../../tee/boundary/src/stdout.rs)

```bash
python3 -B proof/v2-arm64/response_output.py "$revised" > /tmp/response-output.json
cmp /tmp/response-output.json proof/v2-arm64/response-output.json
```

### Cleanup of the client’s owned buffers

From the successful constructor store at `0x38a1c8` to the protocol return at `0x38a308`, four inlined loops wipe the private request and response workspaces. For an arbitrary valid index, each iteration stores one zero at the intended byte and decreases the remaining count. The checker follows all nine combinations of empty, reserved and initialized storage through the actual deallocator calls. It checks that the caller’s response descriptor, fresh backing allocation and live frame survive, and that the original stack and preserved registers are restored. This requires well-formed disjoint live allocations and ordinary allocator and deallocator returns. [Cleanup checker](response_cleanup.py) · [Evidence](response-cleanup.json)

```bash
python3 -B proof/v2-arm64/response_cleanup.py "$revised" > /tmp/response-cleanup.json
cmp /tmp/response-cleanup.json proof/v2-arm64/response-cleanup.json
```

The revised client has the same two 80-byte destructor bodies and all six direct call instructions covered by the stock HOL Light article. The checker compared all eleven binary inputs consumed by that article and repeated the direct-branch census on the revised ELF. On ordinary entry with a valid, disjoint vector descriptor and allocation, these destructors zero the initialized bytes, clear the length and zero the full capacity before handing a nonempty allocation to the deallocator. Empty capacity returns to the caller. This transfers the archived architectural results for those instructions. It leaves the validity of each descriptor at runtime, interrupted cleanup, other plaintext copies and physical erasure open. [Revised ELF binding](buffer_wipe.py) · [Evidence](buffer-wipe.json) · [Original kernel article and preconditions](../native-client-buffer-wipe/README.md)

```bash
python3 -B proof/v2-arm64/buffer_wipe.py "$stock" "$revised" > /tmp/buffer-wipe.json
cmp /tmp/buffer-wipe.json proof/v2-arm64/buffer-wipe.json
```

## Build the verifier

The archived verifier builder checks the earlier parser's source digest.
The V2 preparation script runs that builder's staging step on its pinned Git
revision, compares the relevant source inventories, and replaces the two
unstaged production parser/proof files and native verifier adapter with their
current counterparts. It checks the registry dependencies against the selected
lockfile. The generated Cargo manifest names the same boundary crate root
used by the Verus invocation below. Use Python 3.12 or later, the repository
Rust and Verus tools and a fresh work directory. Configure the ordinary
ARM64 musl compiler, linker and vendored OpenSSL environment for the build.
[Client build recipe](../../experiments/arm64-client/build.sh)

```bash
source scripts/env.sh
work=$(mktemp -d)
python3 -B proof/v2-arm64/prepare.py "$work/verifier" > "$work/stage.json"
"$ZDR_VERUS" --no-cheating --crate-name confined_boundary --crate-type lib \
  --rlimit 60 --triggers-mode silent "$work/verifier/stage/boundary/lib.rs"
cargo build --manifest-path "$work/verifier/host/Cargo.toml" --locked --offline \
  --release --target aarch64-unknown-linux-musl --bin verify-packaged-offer
```

Verus reported 730 obligations verified with zero errors for the staged source.
The executable passed the packaged verifier's existing regression harness
under emulation. These development identities identify the tested builds.
Release signing, native ARM64 Nitro execution and end-to-end application
security remain separate. [Release handoff](../../NITRO-HANDOFF.md)

## Native signature checks on the revised client

The arithmetic checker reads the client identified above. It resolves the
curve list and method tables from this ELF, checks the six P-384 domain
parameters, and follows both tail calls to the ECDSA callback. The dispatch
theorem assumes the ordinary key and group objects retain their default
methods. For normalized signature scalars, the native range gate requires
both `r` and `s` to lie strictly between zero and the group order `n`.
The callback replay checks 33 paths, including invalid scalars, operational
errors, and the final comparison. [Dispatch checker](curve_route.py) ·
[Callback contracts](../client-p384/SCALARS.md)

Given the big-endian digest value `z` and the value `w` returned by inversion,
the successful scalar products supply `z·w mod n` for the generator and
`r·w mod n` for the public key. The machine checks cover 98 combinations of
operand widths and output aliasing, 91 normalization cases, and all 34
division windows across the 13 possible product widths. The second product
can overwrite its right input. This result requires valid live BIGNUM
storage, the selected order in the group, and the modeled allocation,
context, copy and zero-fill contracts. The native input proof below supplies
the unsigned digest and signature integers. Numerical inversion, point
arithmetic and the full signature verdict remain open for this client. [Arithmetic checker](products.py) ·
[Division model](../client-p384-wide-remainder/README.md) · [Replay evidence](scalar-products.json)

Replay with Python 3.12 or later, the Capstone 5.0.7 Python bindings and
library, and the repository's Z3. The evidence records the solver, linked
decoder library and checker source identities.

```bash
source scripts/env.sh
python3 -B proof/v2-arm64/products.py /path/to/nitro-client \
  "$(dirname "$ZDR_VERUS")/z3" > /tmp/v2-scalar-products.json
cmp /tmp/v2-scalar-products.json proof/v2-arm64/scalar-products.json
```

## Native framing of signed Nitro documents

The client and packaged verifier each pass the original payload pointer and
length from `parse` to their linked document decoder. For the hardware's
break-terminated outer map, the decoder checks the opening `bf` and final
`ff`, requests nine fields at offset one, and requires the reader to stop
exactly before the closing byte. For a definite map it accepts counts from
seven through nine in the inline or extended CBOR headers and requires the
reader to consume the entire payload. Empty inputs and lengths above 16,384
are rejected before any input byte is read.

Given the entry reader's result, the decoder checks the seven required field
IDs. The symbolic execution covers all 189 combinations of required ID,
entry count and first match or absence in each executable. A successful
decoder commits the entries and first offset to the output descriptor. The
caller passes that descriptor to `claims`. A refused decoder result causes
the caller to commit its own refusal. The checks assume valid disjoint
storage, including a readable entry array of the requested length on reader
success. Decoding the individual entries, their uniqueness, allocator and
destructor behavior, and cryptographic authentication have separate
obligations. [Native checker](document.py) · [Source grammar and proof](../../tee/boundary/ATTESTATION-DOCUMENT.md) · [Replay evidence](document.json)

Replay with Python 3.13 and the Linux x86-64 `triton-library==1.0.0rc4`
wheel. The evidence identifies both ELFs and the native symbolic-execution
extension. The checker executes each ELF's own instructions.

```bash
python3 -B proof/v2-arm64/document.py /path/to/nitro-client /path/to/verify-packaged-offer \
  > /tmp/v2-document.json
cmp /tmp/v2-document.json proof/v2-arm64/document.json
```

## Original payload bytes at the signature check

For four protected-header octets and any payload of 0 through 16,384 bytes,
the revised client builds the COSE `Sig_structure` over the original bytes.
This includes the closing byte of a hardware report. Under successful
allocation and the ordinary call contracts, the client passes that buffer to
its SHA-384 adapter and passes all 48 returned digest octets, the certified
leaf point and the original signature to its P-384 adapter. Computing the
digest inside OpenSSL, validating the certificate chain, and completing the
P-384 decision are separate dependencies.

The checker uses the archived development client to resolve five address
constants in the existing transfer proof. The growth routine, its allocation
helper and the intact SHA-384 descriptor moved in the revised client. The
checker binds them to their symbols and reruns the instruction checks with Z3
and Bitwuzla on the revised ELF. Verus checks the sequence induction and the
accepted-offer source theorem against the revised verifier stage. It reported
734 obligations verified with zero errors, including dependencies. The native
rules assume readable disjoint objects, stable live bytes across successful
growth and the documented callee contracts. [Transfer model and source induction](../client-cose-signature/README.md) · [V2 checker](cose_message.py) · [Replay evidence](cose-message.json)

With the verifier stage prepared above, use the same Linux Verus tools, the
`triton-library==1.0.0rc4` wheel and Python's `cryptography` package.

```bash
source scripts/env.sh
python3 -B proof/v2-arm64/cose_message.py /path/to/archived/nitro-client \
  /path/to/revised/nitro-client "$work/verifier/stage/boundary" "$ZDR_VERUS" \
  > /tmp/v2-cose-message.json
cmp /tmp/v2-cose-message.json proof/v2-arm64/cose-message.json
```

## Native digest and signature imports

The ARM64 client used in the hardware test passes all 48 original digest
bytes to the ECDSA integer importer. The callback obtains a 384-bit group
order, so it consumes the digest without shifting it. The proof follows
the linked curve constructor and key-group copy, then checks the ordinary
and capacity-scanning width routines. The Rust adapter splits a 96-byte
signature into two 48-byte unsigned integers and installs them in r, s order.
Together with the signed-message check above, this identifies the numerical
inputs at the callback. [Native checker](scalar_import.py) · [Replay result](scalar-import.json)

The instruction proof covers all 49 leading-zero counts in three destination
modes covering fresh allocation, growth and reuse. Each case has a satisfiable entry
and an unsatisfiable counterexample query. The all-zero fast path sets the
limb count to zero and preserves the old sign field. Each non-null context
getter result goes through the sign-and-count clearing routine. Using that
fact later requires the intervening operations to respect their memory
contracts. The replay compares 150 public test calls to the executable
under QEMU, including the SHA-384 digest of `abc`. Five importer controls
and one callback control produce counterexamples. Successful allocation,
stable live storage and the ordinary OpenSSL group are assumptions. The revised inversion caller and its fixed-window arithmetic graph have since been checked. The full P-384 verdict also depends on the linked Montgomery arithmetic, point operations and their error behavior. [Order inversion qualification](order-inverse.md) [Importer semantics](../client-p384-import/README.md) · [Group-order width](../client-p384-order/README.md)

The checker accepts the archived client's ELF and the revised client's ELF.
It checks both hashes, resolves the method tables in the revised image,
and uses the archived proof programs to check its linked instructions.
Use the repository Z3, LLVM 19.1, Triton 1.0.0rc4, Clang, LLD and
`qemu-aarch64` on Linux. The receipt records each tool's identity.

```bash
source scripts/env.sh
python3 -B proof/v2-arm64/scalar_import.py /path/to/archived/nitro-client \
  /path/to/revised/nitro-client "$(dirname "$ZDR_VERUS")/z3" \
  --clang /usr/bin/clang-19 --lld "$(rustc --print sysroot)/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld" \
  > /tmp/v2-scalar-import.json
cmp /tmp/v2-scalar-import.json proof/v2-arm64/scalar-import.json
```
