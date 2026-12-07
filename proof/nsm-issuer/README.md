# ARM64 Nitro attestation issuance boundary

The [device descriptor handoff](DEVICE-HANDOFF.md) traces the pre-fork
`/dev/nsm` open and first Describe request into the guarded worker and its native
attestation issuer. It instantiates the full request-to-ioctl proof at the
actual caller stack addresses. The [first Describe response proof](DESCRIBE-RESPONSE.md)
connects canonical CBOR bytes at that ioctl to the seven native owned fields and the
caller’s actual admission or rejection decision on both selected service images.

This profile checks the selected static service ELF with SHA-256 `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d`. The service gives `Nsm::evidence` a 32-byte binding and receives an encoded attestation document or an error. The 21 HOL Light machine judgments cover these parts of that transfer. [Production caller](../../tee/nitro/src/nsm.rs) · [Theorems](issuer.ml)

| Code in the linked image | Checked behavior |
| --- | --- |
| `Nsm::evidence` at `0xb139a4` | An already poisoned handle returns `Error::Evidence`. The ordinary path requests a 32-byte allocation at alignment one. From its non-null return, both 128-bit halves of the input reach that allocation unchanged. The code supplies the stored file descriptor, a `Some` Vec descriptor with length and capacity 32, and both absent-field sentinels to the linked NSM driver. |
| `nsm_process_request` and the specialized serde serializer | The driver passes the request to `Request::serialize`. Its 32-byte Vec selects `Attestation`, variant five with three fields. Successful serializer cutpoints supply the linked `user_data`, `nonce`, and `public_key` strings, lengths and exact field offsets. The option/byte-buffer helper selects major type two and size 32 for the binding. The native writer receives the two header bytes `58 20` and the unchanged 32-byte slice in their respective calls. For either absent option the writer receives `f6`. |
| Driver and musl `ioctl` | The encoded request length is compared to 4096. After the non-null response allocation, a single machine execution reaches the actual `SVC 0` instruction at `0xb891ac`. Its registers and stack hold Linux syscall 29, the signed file descriptor, the 32-bit request code `0xc0200a00` extended by musl, the input pointer and length, and the output pointer with capacity 12288. After ioctl success, the driver initializes the response decoder with the returned iovec's pointer and length and cursor zero. |
| Return from the native driver | A typed `Attestation` reply returns that decoded document's original Vec descriptor and length through the outer return. Every other decoded tag reaches the store that poisons the handle. From the common error epilogue, the caller receives `Error::Evidence` with poisoning retained. |

Theorems quantify over machine inputs and record each register, memory, alignment and disjointness condition. The extractor checks the complete selected symbols, their call targets, the read-only option layout and field-name constants, and the literal `SVC 0` instruction. The CBOR tests exercise both directions of the vendored Rust codecs with 256 distinct bindings and three document sizes. [ELF bindings](layout.json) · [Codec tests](../../tee/nitro/tests/nsm_issuer_codec.rs)

The positive machine judgments cover the specified instruction intervals. Their cutpoints include successful allocation, completed helper writes and a decoded `Response`. The request-side composition below discharges the encoder cutpoints under successful allocator contracts. The successful response proof below covers one canonical document length. General CBOR response decoding and the allocator implementation remain open. The unexpected-response destructor, device responses outside their allocated buffers, exceptional exits, scheduling and asynchronous interference are outside these statements. Linux ioctl, truthful Nitro issuance for the requested binding, PCR and key identity, signature security and the relationship between this candidate and a deployed measured EIF remain premises. [Application proof status](../../assurance/APPLICATION-PROOF.md)

## Reproduce

Use the repository's pinned HOL Light and s2n-bignum archives, OCaml toolchain and the selected AArch64 ELF. The kernel command rebuilds HOL Light, checks its axiom inventory and requires every named theorem to be closed. It writes source, tool, ELF, log and theorem evidence under `target/nsm-issuer/receipt.json`.

```sh
python3 proof/nsm-issuer/check.py /path/to/service.elf --tools /path/to/pinned-tools --fetch
python3 proof/nsm-issuer/test_binding.py /path/to/service.elf
source scripts/env.sh
cargo test --locked --offline --manifest-path tee/Cargo.toml -p confined-nitro \
    --no-default-features --test nsm_issuer_codec
```

The nine ELF controls recompute each mutated image's top-level hash. The symbol bindings and mapped constants then reject changes to the poison branch, binding copy, response tag, field offset, ioctl buffer size, syscall instruction, request length, field name and CBOR null.


## Committed attestation field bytes

The writer profile follows the candidate's serializer into its linked Vec writer and libc `memcpy`. Starting with room for the encoded field, the present `user_data` case appends the CBOR bytes `58 20` followed by the 32 input bytes. The absent option appends `f6`. Both preserve the complete old prefix, update the logical length and store the successful serializer status. The proofs state the initial Vec layout, writable ranges, separation and machine-code images explicitly. [Field judgments](writer_fields.ml)

The general writer handles zero bytes and every length from 1 through 64 with enough capacity. When the buffer is too small, a separate judgment reaches the actual reserve helper with its allocator arguments. A normal return with enough capacity and the original prefix in the selected buffer suffices for the rest of the writer to commit the bytes. The allocator implementation, capacity available at initial service entry, the enclosing request encoding and device behavior remain open. [Vec writer judgments](writer.ml)

```sh
python3 proof/nsm-issuer/check_writer.py /path/to/service.elf --tools /path/to/pinned-tools --fetch
python3 proof/nsm-issuer/test_writer.py /path/to/service.elf
```

The replay records closed machine judgments, source hashes, ELF bindings and kernel evidence in `target/nsm-writer/receipt.json`. The mutation check changes and rehashes each candidate independently before testing capacity selection, reserve and copy arguments, the byte-string header, the source of the payload and the absent-option byte.

## Growing the buffer for the binding payload

The encoded map, variant and `user_data` key contribute 24 bytes. The byte-string header contributes two more. For the concrete writer state with 26 bytes used and capacity 32, the 32-byte payload triggers a reserve. The candidate computes capacity 64. Its Rust allocation shims dispatch the old pointer and requested size to musl’s `__libc_realloc` at `0xb88c90`. The proof records the saved registers and stack slots needed at the return from that call. A runtime test of the pinned Rust serializer observes both the 24-byte header start and the 26-byte payload start on the host, and compares all emitted bytes to the production Vec encoder. [Native growth judgments](growth.ml) · [Linked functions](growth-layout.json) · [Serializer trace test](../../tee/nitro/tests/nsm_issuer_codec.rs)

A successful, nonnull allocator return with the 26 original bytes in the selected allocation suffices to finish the write. Execution through `finish_grow`, `RawVec::reserve`, the Vec writer and libc `memcpy` preserves the prefix, places all four 64-bit source words at offsets 26 through 57, updates the length to 58 and returns success. The proof permits the returned allocation to have the original address or a fresh address. On a null return, the candidate passes alignment one and size 64 to Rust’s allocation-error handler. The entry-to-ioctl check below reaches this capacity from the initially empty Vec. The musl heap implementation and the error handler after entry remain open.

```sh
python3 proof/nsm-issuer/check_growth.py /path/to/service.elf --tools /path/to/pinned-tools --fetch
python3 proof/nsm-issuer/test_growth.py /path/to/service.elf
```

## Complete request observed at the ioctl

The selected service sends a 77-byte CBOR request for a 32-byte binding and absent nonce and public key. A QEMU fixture calls the candidate's actual `Nsm::evidence` method after initializing its linked musl runtime. At each native Vec writer entry, the debugger reads the existing buffer, logical length, capacity, append source and append length. Five driver snapshots read the completed serializer Vec, binding deallocation arguments, both all-ones absent-option tags and the response allocation arguments and return. At the actual `SVC 0`, the debugger checks that those same request and response addresses reach the two iovecs, along with the expected syscall number, descriptor, ioctl code and complete request. The fixture supplies descriptor −1 so the real syscall fails and the service takes its error path. The runner checks that every candidate load segment retains its original bytes and address. [Fixture](wire_fixture.S) · [Guest observations](wire_vectors.py)

| Native writes in order | Starting lengths | Capacities before the writes |
| --- | --- | --- |
| `a1`, `6b`, `Attestation`, `a3` | 0, 1, 2, 13 | 0, 8, 8, 16 |
| `69`, `user_data`, `58 20`, 32 binding bytes | 14, 15, 24, 26 | 16, 16, 32, 32 |
| `65`, `nonce`, `f6` | 58, 59, 64 | 64, 64, 64 |
| `6a`, `public_key`, `f6` | 65, 66, 76 | 128, 128, 128 |

The fixture uses all 256 cyclic byte patterns from the Rust codec test. Every pattern reached the syscall with the expected request and a 12,288-byte response buffer. Four independently rehashed binaries change the variant name, the first or final field name, or the byte for an absent option. The debugger detects each change in bytes supplied by the real writer at its expected offset. [Executed negative controls](test_wire_vectors.py)

Fifteen HOL Light machine judgments cover the serializer’s outer map, its variant and field-name arguments, the compact CBOR headers for all three fields and the inner map, and the driver's transfer to the ioctl. At a successful serializer return, the 77-byte output descriptor survives the branch to deallocate the original 32-byte binding. With both other fields absent, the driver passes the size check and requests a 12,288-byte zeroed response allocation. Given the canonical request at the successful response-allocation return and the stated separation conditions, the syscall sees exactly those bytes. Only the original binding can have that canonical encoding. [Header judgments](wire_headers.ml) · [Wire and driver judgments](wire.ml)

The 256 full runs establish reachability on those inputs with the actual allocator. The symbolic entry-to-ioctl check below covers every binding under the stated allocator contract. The ioctl and subsequent issuance depend on the kernel and Nitro device.

```sh
python3 proof/nsm-issuer/check_wire.py /path/to/service.elf --tools /path/to/pinned-tools --fetch
python3 proof/nsm-issuer/wire_vectors.py /path/to/service.elf --clang clang --lld rust-lld --qemu qemu-aarch64
python3 proof/nsm-issuer/test_wire_vectors.py /path/to/service.elf --clang clang --lld rust-lld --qemu qemu-aarch64
```

The kernel receipt is written to `target/nsm-wire/receipt.json`. The two fixture commands use a local Unix socket for QEMU’s debugger.

## Committed compact headers and final field

For each compact header used by this request, the native `write_u32` proof follows the call to `Vec::write_all`, the linked musl copy, and the return to serde. With one free byte it preserves the prefix and capacity, appends the expected byte, increments the length, and returns success. The five bytes are `6b` for “Attestation”, `a3` for its three fields, and `69`, `65`, `6a` for the lengths of the three field names. The full-path fixture observes sufficient capacity for those five writes. [Header values](header_values.ml)

For the absent `public_key` field, the full native field routine appends `6a`, the ten ASCII bytes of `public_key`, and `f6` to an arbitrary prior prefix when twelve bytes are available. The local result and Vec descriptor record success and the new length, and the field index increases by one. Specializing the field theorem to 65 bytes used, capacity 128 and field index two converts the canonical prefix through `nonce` into the exact 77-byte request for any 32-byte binding. The service fixture observes that field layout and checks the separation of its writable buffers and code on every run. A separate machine theorem begins immediately after the final null writer returns, follows both serde returns, then follows the driver to the deallocation call for the original binding. The encoded 77-byte Vec remains intact while Rust receives the original source pointer, size 32 and alignment one. The guest test checks the two live stack frames and final index at those boundaries. [Complete field value](public_key_field.ml) · [Canonical field specialization](canonical_field.ml) · [Final-field return](field_return.ml)

```sh
python3 proof/nsm-issuer/check_field_values.py /path/to/service.elf --tools /path/to/pinned-tools --fetch
```

This profile writes its receipt to `target/nsm-field-values/receipt.json`. The symbolic entry-to-ioctl check establishes the earlier writes and the live prefix and capacity under successful heap operations.


## Every 32-byte binding from service entry to ioctl

Both the original service and the framed service execute 1,565 AArch64 instructions from `Nsm::evidence` at `0xb139a4` to the instruction immediately before Linux processes its request, `SVC 0` at `0xb891ac`. Under the allocator contract below, every 32-byte binding reaches the syscall in the 77-byte `nsm_request_wire binding` from the HOL specification. The file descriptor is sign-extended from the issuer object. X8 holds syscall 29, X1 holds `0xffffffffc0200a00`, and X2 points to the input and output iovecs with lengths 77 and 12,288. [Existing HOL wire specification](wire.ml) · [Native execution and contracts](request_execution.py) · [Checked image results](request-evidence.json)

The checker follows the candidate’s actual control flow through the serde routines, Vec writer, reserve helpers, musl copy, driver and ioctl wrapper. It checks the existing prefix, input slice, capacity and length at each of the fourteen writes above. It also checks the last field’s index and absent option, the serializer’s returned Vec and success discriminant, the original 32-byte binding at its deallocation, the response allocation return and all 77 bytes at the syscall. The ordinary route uses 1,040 bytes below the aligned entry SP, apart from the allocator’s own frames. [Executable check](check_request.py)

The input consists of an unpoisoned issuer, an arbitrary 32-bit descriptor, 32 independent binding bytes and valid, disjoint input, return and stack storage. Loaded ELF mappings remain fixed. At Rust’s allocation, reallocation, deallocation and zeroed-allocation entries the check assumes normal ABI returns, live storage of the requested size, preservation of other live objects and preservation of the old allocation’s bytes on growth. Fresh heap bytes, volatile registers and allocator scratch below its incoming SP are arbitrary. New allocations can reuse retired addresses. All sixteen combinations of movement and in-place growth are feasible for the four reallocations.

This is a symbolic execution check using Triton’s AArch64 semantics and the Z3 and Bitwuzla bit-vector solvers. Each solver checks every symbolic branch, effective memory address, allocator call and claimed result for the complete path. Addresses in the execution engine use representative placements. Each live access must equal the corresponding symbolic region base plus its in-bounds offset for all admissible placements. The result ends at the syscall. Heap implementation correctness, kernel/device behavior and AWS issuance remain separate obligations. The response proof below continues this execution under one successful kernel reply.

Run with CPython 3.12 on x86-64 Linux. Each command rejects an unselected ELF.

```sh
python3.12 -m pip install --only-binary=:all: --require-hashes -r proof/nsm-issuer/request-requirements.txt
python3.12 proof/nsm-issuer/check_request.py /path/to/original/nitro-service --controls
python3.12 proof/nsm-issuer/check_request.py /path/to/framed/nitro-service --controls
```

Five semantic controls run after image binding. Swapping the two copied halves of the binding and making the poison branch depend on an unspecified register both admit the same all-zero input execution as the original. The solver produces a counterexample for each. Changing the variant name, absent-option encoding or response allocation size fails at the corresponding writer or allocator call.


## Canonical successful response and owned document return

On both selected service ELFs, assume the ioctl succeeds and supplies a definite-length CBOR map with a single `Attestation` variant, a single `document` field and a 4,396-byte byte string. Its complete 4,422 bytes consist of the following 26-byte prefix and the document. Every one of the 4,396 bytes may vary independently.

```text
a1 6b 41 74 74 65 73 74 61 74 69 6f 6e a1 68 64 6f 63 75 6d 65 6e 74 59 11 2c
```

The machine execution continues from the request proof’s actual SVC state. At the return from the linked serde decoder (`0xb14094`) and the return from the driver (`0xb13a20`), the Rust discriminant selects `Attestation` and the same owned Vec contains the full document. The original issuer’s RET at `0xb13a50` returns to its incoming link register with that allocation, length and capacity 4,396, a clear poison flag, the original SP and X19–X30 restored. The decoder reads within the kernel-reported length. The driver wipes the entire 12,288-byte response staging buffer twice and frees it and the serialized request. Its returned document allocation stays live. [Symbolic execution](response_execution.py) · [Native wipe and errno transfers](response_loops.py) · [Per-image evidence](response-evidence.json)

The symbolic checker starts with an unpoisoned issuer, disjoint live regions and 1,152 bytes of caller stack. It models successful ABI-conforming allocations, 16-byte placement for the response and document buffers, and valid musl thread-local errno storage. Both bit-vector solvers check the native response execution. They check a loop iteration for every unsigned index below 12,288 and both native paths of the errno classifier, including arbitrary initial errno. The kernel premise supplies the same response pointer, the exact returned length and bytes and status zero. The proof makes no claim about the contents’ signature, freshness, relationship to the request binding or origin at a deployed Nitro device. The length-parametric proof below extends the same definite-length response form to the full buffer capacity.

QEMU also calls the original issuer with its real musl allocator on each image. At `SVC 0` the debugger supplies the canonical envelope containing the repository’s historical 4,396-byte AWS attestation sample. It observes the same SHA-256 through serde, the driver and the public return. Two additional concrete runs supply an unknown field name and a truncated reply, and observe `Error::Evidence` with the issuer poisoned. Four instruction substitutions check the byte transfer, returned length, deallocation pointer and wipe. [AWS fixture provenance](../../tee/nitro/tests/fixtures/aws-attestation/provenance.json) · [Guest observations](response_vectors.py)

Use the pinned Python environment above, an AArch64 Clang/LLD and QEMU user mode. The guest attaches through a temporary local Unix debugger socket.

```sh
python3.12 proof/nsm-issuer/check_response.py /path/to/original/nitro-service --controls --clang clang --lld ld.lld --qemu qemu-aarch64
python3.12 proof/nsm-issuer/check_response.py /path/to/framed/nitro-service --controls --clang clang --lld ld.lld --qemu qemu-aarch64
```


## Canonical response for every document length the ioctl buffer can hold

For either selected service ELF, a successful ioctl may return any document of **0 through 12,262 bytes** in the canonical single-variant, single-field map above. For an input of length `n`, the original native issuer returns a Vec of length and capacity `n` holding precisely the supplied bytes. The empty Vec has the Rust dangling sentinel pointer 1. A positive length produces a separate live allocation. The same descriptor is observable at the typed serde return and the driver return. The unpoisoned issuer restores SP and X19–X30 and returns to its original caller. [Per-image results](response-interval-evidence.json) · [Bounded response execution](response_interval.py)

| Document length | CBOR byte-string header | Total envelope overhead |
| --- | --- | --- |
| 0–23 | One byte equal to `0x40 + n` | 24 bytes |
| 24–255 | `58` followed by `n` | 25 bytes |
| 256–12,262 | `59` followed by two big-endian bytes for `n` | 26 bytes |

Both selected workers encode the returned nonempty Vec in the attestation offer. On byte-preserving delivery, the selected client borrows those same document bytes. The worker rejects the empty Vec before writing the offer. [Native offer and socket proof](../offer-wire/README.md)

The envelope uses 23 bytes for the two definite maps and their text keys. The checker accounts for all five canonical CBOR length encodings using widened arithmetic. A 12,262-byte document fills the 12,288-byte iovec exactly. The next length requires 12,289 bytes.

The original request path runs with an arbitrary 32-byte binding. At its actual syscall the model supplies status zero, the same response pointer, the exact envelope length and the indicated canonical content. A symbolic 64-bit length drives the actual decoder through four cases, with a separate case for the empty Vec. The compact-tag case checks the immutable dispatch table for every reachable length. For positive lengths the allocation and copy call sites must supply the intended source, destination and size. The proof assumes an ABI-conforming successful allocator, 16-byte placement for the two buffers, disjoint live objects, the 1,152-byte stack region and ordinary musl TLS.

The linked `memcpy` proof tracks an arbitrary document byte at an arbitrary index. For lengths through 128 bytes it checks seven native paths. Above 128 it checks the first store and prefetched registers, proves that each pass of the real loop advances those registers and commits 64 bytes, and checks the overlapping final stores. Both Z3 and Bitwuzla check byte identity, bounds, coverage, register changes and loop progress. After the copy, the caller retains the document across both full response-buffer wipes and the staging allocations’ release. [Native copy induction](response_copy.py)

Run either selected ELF with the command below. The controls change six instructions or jump-table entries and exercise eleven concrete sizes using the original service and musl under QEMU, including 23/24, 255/256 and the largest admissible response. The debugger supplies the successful kernel reply. Device issuance, document signature and freshness, and its relationship to the request binding remain external premises. Other CBOR map shapes, noncanonical lengths, malformed replies and allocation failures lie outside the universal success claim. [Checker](check_response_interval.py) · [Guest boundary cases](interval_vectors.py)

```sh
python3.12 proof/nsm-issuer/check_response_interval.py /path/to/nitro-service --controls --clang clang --lld ld.lld --qemu qemu-aarch64
```

The selected ARM64 client also has a conditional native proof from receiving the offered document through its production trust and policy gates to the first Noise flight. Linking the two executions requires the service-returned document to be the one received in the client offer. [Client authorization path](../client-approval/README.md)
