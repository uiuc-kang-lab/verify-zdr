# Native SHA-384 in the Linux ARM64 Nitro client

The selected 5,138,936-byte client was built from source revision
`984584d05b04b3012ecb52ed03c71751a395fee9`. Its SHA-256 is
`4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`.
The attestation verifier uses SHA-384 when checking signed messages. This proof
covers the following OpenSSL routines in that executable. [Caller](../../tee/nitro/src/verify.rs) · [Machine theorems](sha384.ml) · [ELF symbols](layout.json)

| Routine and starting point | Machine guarantee |
| --- | --- |
| `SHA384_Init` at entry | Starting with arbitrary context contents, the routine installs the eight SHA-384 initial words from FIPS 180-4 section 5.3.4. It sets both bit-count halves and the number of buffered bytes to zero, sets the digest length to 48 and returns one. Its write ranges cover offsets 0–79 and 208–215. The 128-byte block buffer retains its previous contents. |
| `SHA384_Final` at entry | From any valid buffered context with digest length 48, the exported routine writes the six FIPS digest words in big-endian order, restores the stack pointer and returns one. The theorem covers all 128 residual lengths and either compressor path. |
| `SHA512_Final` after the final padding fill | The routine writes both 64-bit halves of the bit count in big-endian order into the last 16 bytes of the block. It calls the linked compression dispatcher with the context, the block's address and a block count of one. |
| `sha512_block_data_order` at entry | Bit six of the mapped `OPENSSL_armcap_P` word chooses the linked `sha512_block_armv8` entry or the scalar implementation at offset 16. Both paths preserve the context, block pointer, block count and return address at dispatch. |
| `SHA512_Final` after the final compression call | Given an output pointer, the saved frame, digest length 48 and six arbitrary state words, the code selects the SHA-384 path, writes exactly those six words in big-endian order and returns one. Its sole memory write range is the 48-byte output. |

The selected OpenSSL provider stores its SHA-384 callbacks in the ELF's
`ossl_sha384_functions` RELRO table. Method 3 points directly to
`SHA384_Update`, method 2 to `sha384_internal_init`, and method 4 to
`sha384_internal_final`. The checker verifies the table's symbol, size,
terminated entries, unique operation IDs, and these three function pointers.

| Additional machine proof | Guarantee |
| --- | --- |
| Provider initialization and finalization | From entry through the actual `ossl_prov_is_running` call, the initializer passes the original context to `SHA384_Init`. Given 48 or more output bytes, the finalizer passes the original output and context to `SHA384_Final`. With fewer than 48 bytes it restores the stack and returns zero, with writes confined to the saved stack frame. After the low-level final call returns zero or one, the finalizer returns the same status. It writes length 48 on success and retains the prior length on failure. |
| `SHA384_Update` bit count | Zero input length returns success without reading the context or changing memory. For each nonzero 64-bit byte count `n`, the first 15 instructions store the low and high words of the previous total plus `8*n`, modulo 2^128. The theorem covers a carry out of either half and lengths at least 2^61. |

### Production attestation hash adapter

The production adapter also runs with single-instruction register tracing on
the two emulated CPU profiles. For each historical signing input, the empty
message and `abc`, the checker follows the allocation of the EVP method,
all nine registrations from the linked SHA-384 dispatch table and the
terminator. The three digest operations consume the same native state and
the method object selected during construction. The empty update returns
directly. Each CPU selects its compressor automatically and all 16 returned
digests agree with hashlib. Six changes to recorded register values are
rejected. The universal method lookup and cache proof remains open.

[Provider trace checker](check_provider_trace.py) · [Runtime evidence](evidence-provider-trace.json)

The linked `NativeVerifier::hash384` returned the reference SHA-384 digest for
all five signed certificate bodies and the 4,309-byte COSE signing structure
in the historical AWS attestation fixture. Seven further inputs cover the empty
message, `abc`, and lengths 111, 112, 127, 128 and 129. QEMU ran all 13 cases
on Cortex-A53 and on its maximal CPU model. In each fresh process the original
Rust and OpenSSL code initialized the digest through `evp_generic_fetch`,
constructed and fetched the provider method, and finalized the 48-byte result.
The guest CPU selected scalar compression on Cortex-A53 and ARMv8 SHA-512
on the maximal model. For empty input, `EVP_DigestUpdate` returned before
the provider update callback. High-level EVP selection for arbitrary executions
remains an open proof obligation.
[Adapter and CPU checks](check_adapter_vectors.py) · [Checked guest traces](evidence-adapter.json)

To reproduce the 26 executions, run the command below with the same QEMU,
Clang and LLD options as the other runtime checks.

```sh
python3 proof/client-sha384/check_adapter_vectors.py /path/to/nitro-client
```

### ARMv8 SHA-512 compression

SHA-384 uses the SHA-512 block transformation. At the linked hardware entry
`sha512_block_armv8` (`0x45e2c0`), the one-block theorem starts with an
arbitrary eight-word chaining value and an arbitrary 128-byte message block.
The 2,016-byte subroutine interprets input words in big-endian order, expands
the schedule to 80 words, applies the 80 FIPS 180-4 rounds, adds the initial
chaining words back, writes the eight results to the context and returns. Its
memory write footprint covers the 64-byte chaining value and a 16-byte
stack frame. The theorem uses the pinned s2n-bignum ARM semantics for
`SHA512H`, `SHA512H2`, `SHA512SU0` and `SHA512SU1`.
[Round and schedule definitions](hardware.ml) · [Mapped table, entry and return](compression.ml) · [Full subroutine](block.ml)

The checker binds the complete function symbols and the mapped constants.
A closed HOL theorem checks that each linked round constant contains the
leading 64 fractional bits of the cube root of its prime. It enumerates the
primes in ascending order through 409 and checks both exact cubing bounds
for every word. The ELF binder independently derives the 80 constants with
integer arithmetic and compares them with the complete read-only table.
Each theorem states its code and memory separation
conditions. The scalar and hardware one-block results are joined at the public
dispatcher. Remaining obligations include a general multi-block compressor
call, complete update buffering, high-level EVP method selection and trusted
distribution of this client. [Constant theorem](constants.ml)

### Multi-block hardware compression

The hardware theorem starts at the real `sha512_block_armv8` entry with an
arbitrary eight-word chaining state and a contiguous input of `128 * n` bytes,
where `0 < n < 2^57`. It returns the FIPS chaining state after all `n` blocks.
The last eight round pairs preload 16 words into the vector registers. On the
last iteration they reread the current block. The precondition therefore
covers exactly the supplied input span. The routine restores SP and preserves
X29 and the other callee-saved general-purpose registers. The theorem assumes
the selected ARMv8 SHA-512 instructions and the mapped FIPS constant table.
[Native loop and full entry](hardware_bulk.ml) · [Pipelined rounds](hardware_prefetch.ml)

The guarded runner gives the native compressor an inaccessible page immediately
after its input. On each CPU path it compares 108 arbitrary-state compression
results with an independent reference across 27 input sizes from 1 to 256
blocks. The standalone hardware replay uses the shared word-extraction
declarations without loading the scalar machine-code proof.

```sh
python3 proof/client-sha384/check_hardware_bulk.py /path/to/nitro-client --tools /path/to/pinned-tools --fetch --timeout-seconds 14400
python3 proof/client-sha384/check_bulk_vectors.py /path/to/nitro-client
```

### Scalar SHA-512 rounds

The scalar path starts at `0x45d490` with the original state, block pointer
and count. Its entry theorem covers the stack frame, the end pointer, the first
two input words and the initial mapped round constant. The 32 distinct native
round sequences implement the FIPS round on arbitrary working values. The
first 15 process input and load or convert the next message words. The next
17 additionally compute one schedule extension apiece. The last 16 sequences
form the repeating inner loop. A separate set of 21 instruction judgments
checks the intermediate register saves and reloads in the four stack slots.
[Scalar rounds](scalar.ml) · [Stack transfers](scalar_spills.ml) · [Entry](scalar_entry.ml)

At the loop boundary the code tests the prefetched word. The checker binds
the zero sentinel after K[79] at `0x2ff480`, and the kernel verifies that K[32],
K[48] and K[64] are nonzero. On the last block, the verified tail reads the
original context, adds all eight working words, writes the eight results,
restores X19 through X29 and the stack, and returns. When more blocks remain,
the feed-forward tail stores the chaining result and jumps to the block entry
with the next input pointer and the rewound constant cursor. The scalar and
SIMD memory views agree. A single native theorem now connects the entry,
all 80 rounds and 21 scratch-transfer sites, the sentinel checks and the final
feed-forward. For any input block and starting state, it returns the FIPS
block result in the context and preserves X19 through X29. The public dispatcher
returns the same result for either value of the SHA-512 capability bit.
The multi-block checker also follows the scalar back edge across all positive counts below 2^57.
[Composed rounds](scalar_body.ml) · [Scalar one-block theorem](scalar_block.ml) · [Public dispatcher](dispatch_block.ml)
[Loop and return](scalar_exit.ml) · [Nonfinal block](scalar_next.ml) · [Callee-save slots](scalar_abi.ml)

### Multi-block public dispatcher

For every positive count below 2^57, the actual public `sha512_block_data_order`
entry returns the FIPS chaining state for the entire input under either value
of capability bit 6. The scalar proof carries the accumulated FIPS state in
the context and register file, the end pointer, saved return address and
callee-save slots. Each pass executes the native 80-round scalar body and
uses the linked branch to test the incremented source pointer against the
end. Both implementations preserve the incoming stack pointer and X19–X29.
The scalar path writes the chaining context after each block. The common
contract requires that context and the stack scratch are disjoint from the
complete input and the constant table.

[Scalar iteration and return](scalar_bulk.ml) · [Native scalar edges](scalar_loop_edges.ml) · [Public dispatch](dispatch_bulk.ml)

```sh
python3 proof/client-sha384/check_bulk.py /path/to/nitro-client --tools /path/to/pinned-tools --fetch --timeout-seconds 14400
```

### Streaming and finalization control flow

For any valid cursor and positive 64-bit input length, the updater saves the
return address, reads the cursor, and advances the 128-bit bit count. Its
linked instructions test the residual buffer capacity, select the appropriate
copy, and pass the number of complete 128-byte blocks to the compressor.
The trailing copy uses the remaining byte count and its correct input address.

When the existing suffix and new input fit within 127 bytes, a theorem from
the public `SHA384_Update` entry through its return proves the precise
concatenated buffer, both updated bit-count words, the new cursor and success.
When new input completes an existing partial block, the updater passes the
assembled 128 original bytes to the linked compressor, clears the cursor and
keeps the remaining input pointer and length. For any representable bulk
length, the post-compression path copies the exact trailing bytes, updates the
cursor and returns. An arbitrary update still needs the bulk compressor’s
multi-block theorem and the remaining joins between these paths.
[Noncompressing updates](stream_append.ml) · [Completing a block](stream_fill.ml) · [Trailing bytes](stream_tail.ml) · [Nine-theorem replay](evidence-buffering.json)

The finalizer writes the marker at the next byte and selects a second block
exactly when at least 112 bytes are already used. Its two memset calls and
intermediate compressor call have checked arguments and return addresses.
The bounded libc proof supplies the copy and zero-fill values at these sizes.
The finalized buffer and both possible compression calls are connected below.
The updater and general multi-block calls still need a full composition.
[Update control flow](update_buffer.ml) · [Final padding control flow](padding.ml)

### Bounded libc operations

The selected client’s musl `memcpy` copies the exact input bytes for every
length from 0 to 128, including overlapping ranges. Its musl `memset` writes
zero at every destination byte for lengths from 0 to 112, the largest final
padding request. Both contracts preserve memory outside the destination and
return its address. The checker authenticates the complete 396- and 260-byte
symbols in the client ELF.

For clears longer than 96 bytes, the proof checks all 16 destination
alignments. The first stores cover at least 64 bytes and the last stores
cover the trailing 64. The native branch skips the DCZID_EL0 and DC ZVA
instructions throughout this size range.
The client keeps its 0–128-byte copy helper alongside this proof. The service
retains its separately checked 0–64-byte helper. Comparing all 47,420 lines
of the client’s expanded HOL program with its original seven-theorem replay
found 24 source-location lines and the driver checksum written after theorem
output. The proof instructions and code images match byte for byte. The seven
statement hashes come from the recorded original executable.
[Original replay](evidence-memory.json) · [Relocation and source hashes](evidence-memory-relocation.json)

[Copy](memory_copy.ml) · [Short clears](memory_zero.ml) · [Medium clears](memory_zero_medium.ml)

### Finalizing a buffered context

At the exported `SHA384_Final` symbol (`0x45d274`), the proof starts with an
arbitrary eight-word chaining state and pending suffix of 0–127 bytes. For
0–111 pending bytes, the code writes the marker, zero fill and 128-bit length
in one block. For 112–127 bytes, it compresses the marked suffix, clears the
first 112 bytes of a second block and writes the length there. Each actual
compression call executes the public dispatcher and computes the FIPS block
result for either value of the CPU capability bit.

`CLIENT_SHA384_FINAL_FIPS_SUFFIX` relates the six output words to the FIPS
padding byte list for the complete message length, including both words of
the bit count. FIPS 180-4 defines messages shorter than 2^128 bits.
The machine theorem writes both counter words as supplied. The byte-list
corollary encodes eight times the total byte length modulo 2^128. The routine
restores the incoming stack pointer and returns one. Its
preconditions include an already-formed chaining state, the pending bytes,
a 48-byte digest setting, a writable output and the mapped constants and
code. Establishing that `SHA384_Update` produces that context for every
input remains part of the streaming proof.
After the shared memory checker moved its copy-proof source, the finalizer
checker still selected the same 22 HOL articles and all 20 root statements.
The linked ELF regions, proof driver and expanded verifier matched the
recorded canonical replay byte for byte.
[Canonical finalizer replay](evidence-final.json) · [Checker binding](evidence-final-binding.json)

[Finalizer](final_complete.ml) · [FIPS padding bytes](final_bytes.ml) · [Native padding](final_padding.ml) · [Digest output](final_output.ml)

### Short-message API

For a message of at most 127 bytes, the three native entry-point contracts
share a representation of its accumulated bytes. The context stores the
SHA-384 initial chaining words, the 128-bit bit count, the pending bytes,
the cursor and a 48-byte digest setting. Initialization establishes the
empty representation. A call to `SHA384_Update` appends the supplied bytes.
The bound follows from the total message length for every prefix of any
partition, including empty chunks.

Finalization consumes the same context and returns the 48-byte FIPS digest.
Output octet `i` comes from word `i DIV 8` in most-significant-byte-first
order. The API contracts require the caller to provide the entry registers,
mapped constants, stack and disjoint writable buffers specified for each
call. The high-level EVP caller and arbitrary multi-block updates remain
separate obligations. [Native API and byte-list proofs](short_api.ml)

## Reproduce

Use the pinned HOL Light and s2n-bignum tools and an OCaml installation suitable
for the repository's native proofs. The command builds HOL Light from the
pinned inputs and checks the axiom inventory and closure of every exported
theorem. Each replay writes its source, tools, statements and log hashes to
`target/client-sha384/receipt.json`.

```sh
python3 proof/client-sha384/check.py /path/to/nitro-client --tools /path/to/pinned-tools --fetch
python3 proof/client-sha384/check_memory.py /path/to/nitro-client --tools /path/to/pinned-tools --fetch --timeout-seconds 14400
python3 proof/client-sha384/check_final.py /path/to/nitro-client --tools /path/to/pinned-tools --fetch --timeout-seconds 14400
python3 proof/client-sha384/check_short_api.py /path/to/nitro-client --tools /path/to/pinned-tools --fetch --timeout-seconds 14400
python3 proof/client-sha384/check_short_vectors.py /path/to/nitro-client
python3 proof/client-sha384/test_memory_binding.py /path/to/nitro-client
python3 proof/client-sha384/test_binding.py /path/to/nitro-client
python3 proof/client-sha384/check_vectors.py /path/to/nitro-client
```

The finalizer replay writes `target/client-sha384-final/receipt.json`.
The short-message API replay writes `target/client-sha384-short-api/receipt.json`.
The separate libc replay writes its receipt to `target/client-sha384-memory/receipt.json`.
Eight mutation controls exercise its copy and clear bindings.

The 31 SHA-384 binding controls change IV or round constants, length metadata, machine
instructions, provider method pointers, the table terminator or the linked
compression target. Each control recomputes the altered
ELF's hash before checking its symbol bytes and data mappings.


The differential runner requires Clang, LLD, qemu-aarch64 with the `max` CPU,
and the Python `cryptography` package imported by the shared ELF runner.
The options `--clang`, `--lld` and `--qemu` select these executables. It
compares the provider's three actual callbacks with `hashlib.sha384`, including
padding and update boundaries, for 118 cases per path. Another 132 cases per path
start with separately supplied chaining words and compare the dispatcher and
its complete compression routine with a scalar reference for one, two,
three or eight blocks. On each path a further 128 cases call the exported
finalizer directly with arbitrary chaining words, every residual length,
dirty unused buffer bytes and both zero and nonzero high length words.
The runner loads the original ELF segments at their
linked addresses and sets the capability word explicitly for each path.


The buffering replay and direct updater comparisons run with the following commands.

```sh
python3 proof/client-sha384/check_buffering.py /path/to/nitro-client --tools /path/to/pinned-tools --fetch --timeout-seconds 14400
python3 proof/client-sha384/check_update_vectors.py /path/to/nitro-client
```

The replay writes `target/client-sha384-buffering/receipt.json`. The QEMU
runner compares native contexts with a separate reference after each call.
It checks the chaining state, both bit-count words, cursor, digest size and
all live pending bytes for 767 inputs on each CPU path.


### One Update call for an arbitrary message

The production Rust hash adapter submits one byte slice to EVP. The native
contracts for that pattern use one shared message context. Initialization
establishes it for the empty message. A single SHA384_Update processes any
mapped input of fewer than 2^64 bytes, with the code, buffers and stack
satisfying the stated layout. Its aligned-block path runs the linked CPU
dispatcher on the full blocks and copies the remaining bytes. The bit
counter, digest mode, eight chaining words and partial buffer agree with
the message. SHA384_Final serializes the first six resulting words into the
48 FIPS digest bytes. The byte-list proof reconstructs the original message
from its full blocks and suffix before padding.

The three contracts concern the actual native entry points and return to
their supplied link registers. Proving the Rust/EVP caller invokes them on
every input and composing arbitrary-length messages supplied in several
Update calls are separate obligations. The guarded runtime harness exercises
every length from 0 to 511 plus seven page, record and larger-block boundaries
through 32,769 bytes on both CPU paths.

[Message and context](message_value.ml) · [Native multi-block update](update_aligned.ml) · [API contracts](message_api.ml) · [Independent replay](check_one_update.py)

### Rust hash result and EVP update selection

The linked Rust attestation adapter passes its input slice and the selected
method to the OpenSSL Rust hash function. Its SHA-384 accessor reaches
EVP_sha384, which returns the address of the 248-byte sha384_md descriptor.
The ELF binder checks the descriptor in GNU_RELRO, including digest NID 673,
48 output bytes and 128 bytes per block. EVP_DigestInit_ex forwards the
descriptor and its arguments to the internal initialization function.

For zero input bytes, the public EVP_DigestUpdate restores its stack and
returns one directly. For nonempty input, the stock ARM model follows the
provider path through the load from the selected method's update slot,
restores the caller's frame and reaches BR X3 with the native SHA384_Update
address and unchanged input pointer and length. The nonempty theorem
requires an initialized provider context with the stated flags, fields and
callback. The terminal indirect instruction is checked in the ELF and is
outside the stock execution theorem. General dynamic method construction and
the high-level Rust hash routine still have independent obligations.

Given a successful internal Rust hash result with length 48, the linked
Nitro adapter writes the Some tag and the exact 48 input digest bytes and
restores the stack and callee-saved registers. Every other length from 0 to
64 produces None. The test invokes the actual continuation for each of the
65 lengths and checks all 49 output bytes and the returned stack pointer.

[EVP entry points](evp_edges.ml) · [Rust result and argument passing](adapter_result.ml) · [Replay](check_evp_edges.py)

### Register-indirect EVP provider call

The selected AArch64 ELF ends the nonempty EVP_DigestUpdate provider path
with `BR X3`. A separate pinned instruction-model patch decodes this
register-indirect branch, reads its destination before changing the program
counter and records the source and destination in the jump event. The public
call theorem follows all 17 instructions to the linked SHA384_Update entry
with the provider state, input pointer, byte count and original return
address. It assumes the specified initialized provider context. The selected
ELF places the callback in executable text. The instruction model omits
platform-specific branch target enforcement. The stock-model prefix is
reproducible separately.

The same instruction model executes 129 instructions of the original
evp_md_from_algorithm constructor. Starting with the selected dispatch-table
address and a method object with zero callback fields, it initializes the
cursor and counters, copies the description and installs all nine linked
function pointers in the method object. The terminator reaches the
constructor's validity check with five required callbacks counted. The proof
binds the 160-byte RELRO dispatch table and the 16-byte read-only jump table.
Provider lookup, cache behavior and allocation of the initial method remain
separate obligations.

The decoder checks cover all 32 register encodings, two reserved neighbors
and the neighboring RET opcode. A QEMU fixture exercises the linked public
EVP entry with a prepared method and compares 513 SHA-384 digests per CPU
profile with Python's hashlib.

[Instruction and caller proofs](evp_branch.ml) · [Provider constructor](registration.ml) · [Model patch](branch-model/register-branch.patch) · [Replay](check_evp_branch.py) · [Linked cases](check_evp_branch_vectors.py)
