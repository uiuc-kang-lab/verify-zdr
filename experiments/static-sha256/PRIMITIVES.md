# Linked X25519 and ChaCha20-Poly1305 proofs

These proofs concern the opt-in ARM64 service ELF with SHA-256
`dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d`.
The binary is the same one used for the [SHA-256, HMAC, and Noise HKDF proofs](README.md).
Each machine theorem states its entry PC, memory assumptions, result and allowed changes.

## Extended ARM model

The linked X25519 routine now has one theorem from its raw scalar and peer
inputs to its original return. For every pair of 32-byte inputs, it returns
the RFC 7748 Montgomery coordinate, including the all-zero result. The proof
uses six instruction forms added to a private copy of the pinned ARM model.
The new checker authenticates the patch, the two changed files and the rest of
the model tree. The model and independent ISA comparisons are described in
[the instruction reference](arm-model/README.md).

| Linked boundary | What the kernel checks |
| --- | --- |
| X25519 | `CANDIDATE_X25519_RFC7748` executes the final vector selection in the model and discharges the last instruction premise of the original proof. |
| ChaCha20 | Both the scalar routine and the one-block bulk routine run from ABI entry through return. The latter XORs 64 input bytes with the RFC block. The separate bulk-loop step covers one arbitrary in-range index and its counter increment. |
| Shared secret validation | The writer and reader load the two halves of the DH result. Their SIMD gates branch to rejection exactly when all 32 bytes are zero. For a nonzero result, each reaches the start of its HKDF path with the exact result in the input slot. The Snow method itself returns its result to the caller. |
| Handshake cipher dispatch | Starting from the stack slot of the second HKDF output, the two handoffs install the 32 bytes in the receiver and enter the actual linked Snow routine with nonce zero and the role’s buffers. Separate retirement proofs call the setter and establish 32 zero bytes in the receiver on return. |

The stack, memory layout, linked code images and initialized receiver/vtable
conditions appear in each theorem. Composing those conditions across the DH
provider, native HKDF, full Noise methods, transport and application remains
necessary for the end-to-end result.

The extended-model replay checked 179 closed statements against 35 linked
symbols and 11 data regions. Of these, 139 have the same statement hashes
as the original replay and 40 are new. Two original statements about gaps
in the old decoder apply only to that model. A separate run on the unmodified
model reproduced all 141 published statement hashes. The evidence includes
the kernel log digests and the X25519, low-order, key installation and ChaCha
statements. [Extended replay evidence](native-boundary-evidence.json)

To replay these results against the same ELF and authenticated upstream tools:

```sh
python3 experiments/static-sha256/check_boundaries.py /path/to/candidate.elf \
  --tools /path/to/pinned-proof-tools --fetch
```

## Writer public key and initial transcript

The linked Noise writer at `0xb06eb8` calls its public-key adapter, hashes the
previous 32-byte transcript and the returned 32-byte public key, then enters
the private DH adapter at `0xb0ea80`. The SHA proof covers the block boundary
in the second input update and checks the 32-byte digest at its caller.
The consecutive input bytes `00` through `3f` produce the SHA-256 digest
`fdeab9acf3710362bd2658cdc9a29e8f9c757fcf9811603a8c447cd1d9151108`.

The public-key adapter clamps its private input, dispatches to Snow, obtains
the public slice through the linked getter at `0xb41ce0`, snapshots it, and
calls the setter again with 32 zero bytes. At adapter return its temporary
private bytes are zero, the retired Snow object has private value zero, and
the writer receives the first setter’s public field. The getter occupies the
eight-byte GNU_RELRO slot at `0xbae428`.

`CANDIDATE_NOISE_WRITER_ENTRY_TO_DH_FROM_FIXED_BASE` retains exactly two native
execution premises at Dalek's `MontgomeryPoint::mul_base_clamped`, address
`0xb4555c`. One supplies the installed public point and one supplies the retired
public point. Both permit 4,864 bytes of inner stack. The complete Snow setter
uses a 4,992-byte span including its own frame. Completing those arithmetic
premises requires the linked Edwards scalar multiplication. The theorem ends
at the first private DH provider's entry. `CANDIDATE_NOISE_WRITER_INITIAL_LAYOUT`
checks a concrete allocation against every address-only guard.

The writer then calls the private DH adapter. From the actual return of the
first transcript hash, `CANDIDATE_NOISE_WRITER_HASH_TO_PRIVATE_FIXED_BASE`
follows the nested calls through the Snow setter to the next Dalek entry. It
checks the clamped private scalar in both the provider object and Dalek’s input
buffer, the saved caller registers and return addresses, and the public key
and first transcript digest retained by the writer.

`CANDIDATE_NOISE_WRITER_PRIVATE_FIXED_IMAGES` connects the original writer
entry to this third Dalek invocation. Its two earlier fixed-base calls remain
explicit execution premises. It binds the linked setter and memcpy, the
9,464-byte Dalek code range, the 16-byte selection constant and the 240-byte
Edwards constants and basepoint range. The checker also verifies an ARM state
containing all five snapshots and a concrete allocation satisfying the memory
layout of the composed writer.

For the intervening variable-base computation,
`CANDIDATE_SNOW_DH_ADAPTER_ABI` follows the linked Snow method through the
complete 255-round Montgomery ladder and its return. It writes the RFC 7748
result to the adapter’s output, restores the incoming stack and preserves
X19–X29. Its memory frame consists of 1,776 stack bytes and the 32-byte output.
The proof also checks that clamping the adapter’s private input a second
time produces the same RFC 7748 result. From the first setter’s return,
`CANDIDATE_DH_ADAPTER_RFC7748_CONTRIBUTION` follows the vtable dispatch to the
Snow method and back to the adapter. It checks status 255, the 32 result bytes,
and the caller’s seven saved register words at the real return offset +136.
The fixed- and variable-base code predicates share ten subroutines. HOL checks
each byte slice against the combined Dalek image and constructs one ARM state
containing all the code and constants for both methods.

At the shared DH adapter’s successful method return, Snow supplies status 255
and 32 output bytes. `CANDIDATE_DH_ADAPTER_RESET_SOME_LINKED_IMAGES` follows
the actual adapter through its second setter and original return. It clears
the provider’s private field and the adapter’s 32-byte private temporary, returns
`Some` with the same contribution bytes, and restores the caller’s saved
registers. One explicit Dalek execution supplies the recomputed public field
for the zero-input setter. This interface applies to both Noise roles.
`CANDIDATE_DH_ADAPTER_RFC7748_SOME_RETURN` joins that retirement to the
variable-base computation, from the first setter’s return through the
adapter’s original return. Its output payload equals the RFC 7748 result
for the installed scalar and peer, including a zero result.

The original writer reaches this same return at `0xb06eb8+112`. Its private
adapter returns `Some` with the 32 little-endian bytes of X25519 for the
original private input and peer. The earlier public key and its transcript
digest survive this computation. The provider again contains a zero private
key and the matching retired public key. This cutpoint precedes the writer’s
zero-contribution check, so it also covers low-order peers.
`CANDIDATE_NOISE_WRITER_SHARED_GATE` follows that check. Starting from the
same inputs, a zero Montgomery coordinate reaches the rejection block at
`0xb06eb8+1036`. A nonzero coordinate reaches the HKDF path at
`0xb06eb8+204` with the exact contribution in its 32-byte stack slot.
`CANDIDATE_NOISE_WRITER_RFC7748_HKDF_INPUT` continues to the first native
HMAC at `0xb0740c`. Its key pointer refers to the original chaining key.
Its data pointer refers to the 32 little-endian bytes of the RFC 7748 result.
The proof checks all five arguments and the real return address at writer
offset +228. The 13 HKDF code, constant and receiver ranges stay intact
through the preceding writer and DH calls.
`CANDIDATE_NOISE_WRITER_RFC7748_HKDF_SHA256` then connects those bytes to
the native three-HMAC schedule. It reaches writer offset +308 with the two
Noise HKDF-SHA-256 outputs in the caller’s +256 and +128 slots. Its arguments
are the original chaining key and the RFC 7748 bytes for the writer’s
original private input and peer. The linked fixed-base routine still supplies
the single native arithmetic obligation. A concrete address allocation
satisfies the full writer and HKDF layout.

The same shared-secret gate preserves the original destination register and
saved return address. The native three-HMAC schedule tracks the assignment
`X24 = SP + 160` through the final HMAC return, and its write frame preserves
the public key, transcript and return-address slots. Starting at writer +308, the native copy keeps the
first HKDF output in the +96 slot. The linked indirect cipher setter installs
the second output and returns at writer +488 with its receiver, vtable and
retirement method registers. The copy and setter theorems identify their
write ranges so earlier transcript and return-address slots can be carried
through the calls. `CANDIDATE_NOISE_WRITER_RECORD_DISPATCH` connects this
installation to the original three-HMAC inputs. At +488 the cipher receiver
contains T2, the future chaining-key slot contains T1, and the saved public
key, transcript digest, destination and return address have their incoming
values. The domain proof covers the SHA, HMAC and cipher images, adapter
method pointers and read-only constants across the combined write frame.
Both verified uses of the libc memcpy image bind the same 188 bytes.
A constructed ARM state contains all of these images, methods and constants
simultaneously at the writer’s concrete receiver allocation.

For a nonzero X25519 contribution, `CANDIDATE_NOISE_WRITER_RFC7748_WIRE_RETURN`
joins the original writer entry to the caller’s return PC. The 48 output bytes
are its 32-byte public key followed by the nonce-zero ChaCha20-Poly1305 tag
under T2. The writer commits T1 as the new chaining key and computes
SHA-256 over the public-key transcript digest followed by the 16-byte tag.
It returns success with its caller’s stack restored, the cipher key zero, and
the two reported stack wipe regions zero. The original-entry contract assumes
initialized method tables, the bound ELF images, nonoverlapping workspaces,
and the single linked fixed-base subroutine specification.
For a zero contribution, `CANDIDATE_NOISE_WRITER_RFC7748_REJECT_RETURN` returns
false to the original caller, erases the 64-byte rejection scratch area, and
preserves all 48 destination bytes and the complete 64-byte symmetric state.
`CANDIDATE_NOISE_WRITER_ZERO_PEER_RETURN` proves this outcome for an all-zero
encoded peer and every private scalar.
`CANDIDATE_NOISE_WRITER_COMPLETE_RETURN` covers both return values for every
private scalar and encoded peer in one statement. Its postcondition and write
frame depend on whether the RFC 7748 shared coordinate is zero. Both branches
admit the same concrete allocation and use one linked fixed-base contract.
The complete entry predicate has a constructed ARM state for every private scalar,
peer, initial chaining key, previous transcript digest, 48-byte destination value
and caller return address. Its registers and memory contain the selected methods,
all the linked images and the original inputs at the same time.
`CANDIDATE_NOISE_WRITER_COMPLETE_EXECUTION` starts at such a state and reaches
the branch-specific return under that single fixed-base contract.
`CANDIDATE_NOISE_WRITER_DH_RETIRED_RETURN` establishes the same complete
return and the final 64-byte Snow DH object in one postcondition. On both
branches its private half is zero and its public half is the canonical
X25519 output for an all-zero private scalar and basepoint 9. The theorem
checks that later HKDF, cipher and transcript writes preserve those bytes.

The independent writer harness also executes through the original return.
For 17 nonzero peers it compares the entire 48-byte record, both next-state
hashes, and the retired receivers with Python cryptography and hashlib.
Seven low-order peers return false and preserve the output canary and
original symmetric state. A changed second HKDF expansion counter is run
through all 24 returns to test its effect on the tag and committed transcript.

`CANDIDATE_NOISE_WRITER_SHARED_SECRET_RFC7748` identifies each of the four
fixed-base calls in the two setters and their retirements.
`CANDIDATE_NOISE_WRITER_SHARED_FROM_FIXED_BASE_RULE` uses one subroutine
obligation for the linked Dalek entry at `0xb4555c`, on arbitrary scalars.
It requires that execution to write the canonical 32-byte encoding of X25519
with basepoint 9. Discharging this obligation requires the fixed-base Edwards
implementation. The writer’s 5,520-byte nested stack layout has a concrete
address witness in `CANDIDATE_NOISE_WRITER_SHARED_LAYOUT`.

The Edwards table constructor copies 1,280 bytes using the linked memcpy at `0xb8d220`. `NOISE_FIXED_MEMCPY_LOADED` proves the caller has loaded all 396 instruction bytes. Its 188-byte prefix serves the other native calls, and the 208-byte tail covers the bulk-copy loop and return. The same six protected code and data regions survive the adapter reset.

Run the focused cumulative replay against the candidate and pinned HOL tools.

```sh
python3 experiments/static-sha256/check_writer_public.py /path/to/candidate.elf \
  --tools /path/to/pinned-tools --timeout-seconds 14400
python3 experiments/static-sha256/check_writer_shared_vectors.py /path/to/candidate.elf
```

The second command runs 24 writer invocations under QEMU, checking both gate
destinations against an independent X25519 implementation and SHA-256. It
compares the public key, first transcript digest, returned option, saved shared
key and the retired provider bytes. Seven inputs take the zero branch. Three
instruction mutations exercise the reversed branch, a changed peer argument,
and a skipped retirement across the same 24 inputs. For the 17 accepted
inputs, the runner also checks the actual HMAC extract arguments, extracted
key, and both Noise expansion outputs against independent HMAC-SHA-256.
Changing the second expansion’s counter changes its expected output. The
seven low-order inputs take rejection before this first HMAC call.

## Native handshake on the candidate

Both Snow cipher methods now have raw-input-to-return proofs for the Noise
handshake. The writer takes an arbitrary key, nonce and 32-byte transcript,
derives the Poly1305 key in the linked ChaCha20 code, writes the 16-byte RFC
8439 tag and returns length 16. The reader accepts exactly this same tag.
Its two returns set the Rust result to `Ok(0)` or the authentication error,
restore the caller’s stack and preserve the supplied destination bytes.
Separate results track callee-saved registers and selected erased stack
locations through the return.

A fresh HOL Light replay on the opt-in ARM64 service checked 346 named results together. All 112 SHA/HMAC integration statements and 179 primitive statements match their earlier accepted fingerprints. The replay adds 55 handshake results and binds 193 repository inputs to the recorded proof source. The kernel checked the six-class ARM instruction-model extension. The numerical AEAD result covers an empty handshake payload and 32 bytes of associated data. Independent QEMU runs on both the original and framed service images passed 490 primitive cases each. [Cumulative kernel and execution evidence](noise-handshake-evidence.json)

| Connection | Entry and result |
| --- | --- |
| Shared-secret provider | Given a private key in the Snow receiver and a 32-byte peer, the linked `Dh25519::dh` method calls Dalek, writes the RFC 7748 output, wipes its temporary and returns to its caller. The native setter’s separate basepoint multiplication remains a provider-initialization obligation. |
| Shared secret and key schedule | On a nonzero returned contribution, the Noise caller executes all three native HMAC calls and obtains both reference HKDF outputs. A separate execution from the start of HKDF follows the second output through cleanup, installation and the indirect branch to Snow. Zero enters a separate rejection path. |
| Cipher and enclosing protocol | The complete methods use the same tag function in the kernel. The outer reader retires its key before checking the authentication result. Its rejection preserves the old state. On the writer, after the transcript hash returns, the output is the 32-byte public key followed by the 16-byte tag. |
| Nonempty data | A fresh stream cursor and a positive multiple of 64 bytes have an entry-to-return ChaCha XOR proof, including the counter budget. A full transport AEAD proof must also cover residual lengths, arbitrary authenticated-data lengths, failure behavior and the surrounding record code. |

### Transcript update and 48-byte record

From the writer’s cipher dispatch at offset 488, the native code computes the
nonce-zero tag over the 32-byte transcript, clears the 32-byte cipher key, and calls the linked
SHA-256 adapter on the transcript followed by the 16-byte tag. It commits the
chaining key and digest, writes the public key followed by the tag, and returns.
The reader parses this exact 48-byte wire layout at its public entry and reaches
its earlier 32+32 hash call with both fields intact. Any other input length
returns failure with the original 64-byte state and saved registers.

From offset 308, with both HKDF outputs in reader scratch, the authentication
theorem follows key installation and both return paths. A matching tag commits the peer, the new
chaining key and the SHA-256 transcript update. A mismatch preserves the old
state. Separate judgments start at the three-HMAC key schedule and run through
each Snow cipher's return using the original transcript and the derived key.

The clean cumulative replay checked 384 closed statements. All 346 previous
statement fingerprints match, and the 38 additions cover the transcript and
record paths. The same nine intermediate machine statements retain their
explicit instruction or subroutine premises. The evidence records the 216 repository input hashes as a
single digest, the 199 ordered proof sources and 45 prepared machine images. A
separate replay checked all 38 added exports from the 23 new sources. Its
labeled record has SHA-256
`461f4cbfe74259518ef4fe7979159d9f05e0a77239908a10dc0fc201fa4c8d53`.
[Transcript statements and replay evidence](noise-transcript-evidence.json)

One concrete address layout satisfies the two HKDF-to-Snow and empty-cipher
call guards. Each native entry still requires its linked code and method slots,
compatible buffers, stack alignment and the specified disjoint memory regions. This
profile leaves the reader’s initial 32+32 hash sequence and full provider
setup to be composed across the public methods. Transport records with nonempty
payloads, release binding and the application security claim have separate
obligations.

The combined command replays the SHA, DH and cipher definitions in one
kernel. It rebuilds the proof tools, extracts the symbols from the candidate
ELF and reports the actual theorem statements in the local receipt.

```sh
python3 experiments/static-sha256/check_handshake.py /path/to/candidate.elf \
  --tools /path/to/pinned-proof-tools --fetch --timeout-seconds 14400
python3 experiments/static-sha256/check_dh_vectors.py /path/to/candidate.elf
```

The second command runs the complete linked adapter with two published RFC
vectors, four low-order inputs and 32 independently calculated seeded cases.
For each role it also runs 289 distinct values through a copy of the linked
zero-test instructions in both register orders. All original load segments
are checked against the candidate ELF.

## Original pinned-model results

| Path | Reach of the proof |
| --- | --- |
| Handshake cipher selection | The static constructor loads the NSM cipher method and the ChaChaPoly choice. The NSM resolver delegates to Snow. The default resolver requests a zeroed 32-byte allocation and returns the ChaChaPoly vtable on allocation success. The constructor installs the object and table at offsets 40 and 48. |
| Handshake writer and reader | At the writer's indirect encryption call, the registers select the linked Snow routine, nonce zero, 32 bytes of associated data, an empty payload and a 16-byte destination. The reader selects the linked decryption routine with the corresponding 16-byte tagged input. Both retirement call sites select the same 32-byte zero key. Snow's setter copies the bytes into the cipher object. The pinned model stops at the indirect branch instruction (`BLR`). |
| X25519 ladder | The raw entry clamps 32 scalar bytes, masks the high bit of the peer coordinate and reaches the first differential call with the two initialized projective points. From raw entry the machine executes all 255 differential calls through their last return. Each call executes ten field subroutines and writes all four coordinates. Its limb bounds hold at the next iteration. A 255-round theorem relates all four resulting residues to the RFC 7748 recurrence and covers zero coordinates. |
| X25519 field and output | Field multiplication and repeated squaring have entry-to-return proofs. The native exponentiation chain and the following affine conversion compute the canonical field quotient. From the linked affine call at ladder offset 656, the caller returns its 32 little-endian bytes and restores the saved registers. A zero denominator yields 32 zero bytes. The complete raw-entry-to-return theorem joins these results and gives the RFC 7748 value for arbitrary scalar and peer bytes. It requires the zero-mask behavior of the SIMD `BSL` at ladder offset 640. The separate raw-entry-to-255-round result requires no instruction-semantics premise. |
| ChaCha20 | Both linked round functions execute ten column/diagonal double rounds. The single-block suffix adds the input state, stores the output and advances the counter. The bulk suffix also XORs the keystream with the payload and establishes the cursor and branch outcome. The whole-block theorems carry explicit transfer premises for two single-block or four bulk-path `FMOV` instructions. |
| Poly1305 | The native initializer clamps the one-time key and installs the pad. Each full block updates the accumulator modulo `2^130−5`. The native finalizer returns the low 128 bits of the reduced accumulator plus the pad, and clears the retired 56-byte backend. A separate arithmetic proof covers arbitrary lists of full blocks and checks the RFC 8439 example. |
| Handshake authentication | The detached reader consumes the two 16-byte transcript blocks and the encoded length block. The detached writer returns success and writes the computed 16 bytes. With initialized Poly1305 state, the reader’s return status is 0 precisely when the received tag equals the RFC 8439 calculation, and 1 otherwise. Both outcomes restore the incoming stack pointer, return to the incoming link register and clear the 129-byte ChaCha state, buffer and cursor. |

The machine statements give the exact instruction addresses, input representations and writable
memory ranges. The handshake theorems specialize to a 32-byte transcript, an empty payload
and a fresh stream cursor. Both fresh-key results start with the actual clamped representation
of the one-time key, the empty accumulator and the additive pad. The linked Snow wrappers also have proofs for construction of the
counter-zero ChaCha input and the counter-one payload state. A whole-block execution still
requires the decoder transfers above. The wipe results describe the named architectural memory.

The strongest exported statements are `CANDIDATE_X25519_RAW_255_RFC`,
`CANDIDATE_X25519_RAW_RETURN`, `CANDIDATE_AEAD_NOISE_ENCRYPT_FRESH_KEY`
and `CANDIDATE_AEAD_NOISE_AUTHENTICATE_FRESH_KEY`. Their recorded statements give the
input conditions, state predicates and permitted writes. [Statements and fingerprints](primitive-evidence.json)

## Replay

Use the exact candidate ELF produced by the [candidate build](README.md). The proof command
uses the same OCaml, HOL Light and s2n-bignum setup as the integrated SHA-256 replay.
It authenticates the upstream archives and source trees, rebuilds HOL Light, checks the
theorems for open hypotheses and free term variables, audits the kernel axioms and writes
the statements and hashes to `target/static-primitive-proofs/receipt.json`.

```sh
python3 experiments/static-sha256/check_primitives.py /path/to/candidate.elf \
  --tools /path/to/pinned-proof-tools --fetch
```

The checker verifies the ELF identity and the linked name, address, size, executable mapping
and bytes of each selected function. It separately verifies the read-only numeric tables
and the GNU_RELRO method slots used in the machine statements. The recorded run checked 141 theorem statements from 75 source modules against 30 linked
function symbols and eight data regions. All 112 statements from the previous SHA-256,
HMAC, HKDF and curve-input replay retained their published hashes. [Replay evidence](primitive-evidence.json)

## Independent execution

The optional vector runner needs Python's `cryptography` package, Clang, LLD and
`qemu-aarch64`. It copies all loadable candidate segments to their original addresses and
compares the permissions and every mapped byte before it invokes the three complete Rust
routines from a separate test entry point.

```sh
python3 experiments/static-sha256/check_primitive_vectors.py /path/to/candidate.elf
```

The 61 X25519 cases include RFC 7748 key agreement, both representations of the high
peer bit, low-order inputs and 48 independent exchanges. The 58 encryptions and 58
decryptions include RFC 8439 Appendix A.5 and lengths around the 16-byte and 64-byte
boundaries. Another 313 calls change the tag, ciphertext, associated data or nonce. Six
handshake inputs exercise nonce zero and an empty payload, with a separate rejection for
each of the 16 tag bytes. On rejection Snow's destination contained the copied ciphertext
body. The full test run performs 490 calls.

## Remaining application obligations

1. Join the public reader’s 32+32 transcript mix, the initialized DH provider,
   the low-order branches and the key schedule to the authenticated method
   returns. The corresponding writer proof also needs its public-entry prefix.
2. Extend the empty-handshake AEAD proof to arbitrary supported payload and
   associated-data lengths, including padding, counter limits and the output
   buffer on each return path.
3. Establish allocator and receiver lifetime conditions at the proven indirect calls. Compose Noise, attestation, model
   execution, error handling and cleanup at the service entry point under explicit I/O,
   entropy and platform assumptions. Relate the resulting implementation trace to the
   application's security property and its computational cryptographic assumptions.
4. Bind the verified build, configuration, client policy and measured enclave image to
   release acceptance. The existing application plan gives the criteria for deployment.
   [Application proof checklist](../../assurance/APPLICATION-PROOF.md)

## Noise reader shared-secret gate

For a 48-byte packet, the public reader at `0xb06660` hashes the previous transcript and the packet’s first 32 bytes. It installs its private key, computes the RFC 7748 contribution with those peer bytes, resets the DH receiver, and tests the returned contribution. `CANDIDATE_NOISE_READER_RFC7748_GATE` proves that this native branch takes the zero-result exit at offset 1148 or the HKDF path at offset 208. `CANDIDATE_NOISE_READER_RFC7748_REJECT_RETURN` follows the zero-result branch back to the original caller. It proves the None return, preservation of the 64-byte symmetric state, zeroing of the 64-byte rejection temporary, and restoration of the saved registers. `CANDIDATE_NOISE_READER_RFC7748_GATE_LAYOUT` gives a concrete allocation satisfying the gate's geometry.

The external fixed-base execution premise specifies the linked Edwards operation at `0xb4555c`. The two setter calls instantiate this same rule for the installed private key and the zero-key reset. The variable-base X25519 operation uses the native 255-round theorem. Entry assumes the specified initialized adapter, method table, code images and stack allocation.

Replay the HOL exports and independently exercise the linked reader with the following commands.

```sh
python3 experiments/static-sha256/check_reader_public.py "$ELF" --tools "$TOOLS" --timeout-seconds 21600
python3 experiments/static-sha256/check_reader_shared_vectors.py "$ELF" --qemu qemu-aarch64
```

The executable test uses the original public reader on valid records, altered tags, low-order peer encodings and wrong lengths. It compares the returned peer, 64-byte symmetric state, cipher key and 64-byte DH object against an independent X25519, HKDF, SHA-256 and ChaCha20-Poly1305 calculation.

The paired runner calls the original writer and reader in one ARM64 process. Each peer has its own adapter, DH receiver, SHA receiver, cipher and symmetric state. The reader consumes the writer’s 48-byte destination buffer directly. The checker compares both states, both retired cipher and DH objects, the bytes written and the peer returned. It also changes the tag in place and supplies a different receiving private key to exercise rejection.

```sh
python3 experiments/static-sha256/check_handshake_roundtrip_vectors.py "$ELF" --qemu qemu-aarch64
```

`CANDIDATE_NOISE_READER_RFC7748_HKDF_VALUES` follows a nonzero contribution through all three native HMAC calls. The reader's two 32-byte output slots contain T1 and T2 of HKDF-SHA256 on the original chaining key and little-endian RFC 7748 contribution. It preserves the saved caller bank, the wire peer and tag, and the already mixed transcript. `CANDIDATE_NOISE_READER_INITIAL_WIRE` constructs a full ARM entry state with the SHA, Dalek and Snow code and method tables for any 48-byte record, raw scalar and initial symmetric state. `CANDIDATE_NOISE_READER_RFC7748_HKDF_LAYOUT` checks the protected and writable ranges at that same allocation.

`CANDIDATE_NOISE_READER_COMPLETE_RETURN` follows an incoming 48-byte record from the original ARM64 reader entry to its caller for every scalar, peer and tag. A zero X25519 contribution returns `None` and preserves the previous 64-byte symmetric state. For a nonzero contribution the reader runs HKDF-SHA256 and Snow's nonce-zero authentication. A tag mismatch returns `None` with the previous state. A match returns `Some(peer)` and commits the first HKDF output and the SHA-256 transcript digest. The postcondition also identifies the wiped stack and cipher locations on each branch.

`CANDIDATE_NOISE_READER_COMPLETE_ENTRY` constructs a compatible initial ARM state. `CANDIDATE_NOISE_READER_COMPLETE_EXECUTION` proves eventual execution from that state under the named fixed-base subroutine rule. Both private-key installation and the zero-key reset use this rule. Discharging it against the Edwards implementation requires loading the entire 396-byte memcpy routine used by the table copy.

### Original authenticated handshake endpoints

Run the reader and writer with the full Edwards provider and both numerical RFC 7748 identities in one HOL Light kernel.

```sh
python3 experiments/static-sha256/check_handshake_verified.py "$ELF" --tools "$HOL_TOOLS" --timeout-seconds 108000
```

The four `CANDIDATE_NOISE_*_VERIFIED_*` exports cover the original writer and reader. Each `VERIFIED_RETURN` is a native guarantee for callers satisfying the stated address and entry conditions. Each `VERIFIED_EXECUTION` constructs an initialized entry and gives an eventual ARM return for the supplied protocol inputs. The provider's fixed-base rule is discharged using the loaded Edwards scalar multiplication, the 396-byte memcpy image and the numerical correspondence with standard X25519.

The receipt also records the provider's machine and arithmetic statements, ELF bindings, tool identities, checked source hashes and kernel log. Transport records, application inference, attestation, operating-system services and hardware assumptions are tracked separately in the application proof.

### Agreement between the original writer and reader

`CANDIDATE_NOISE_HONEST_HANDSHAKE` quantifies over both 32-byte private inputs and the initial chaining key and transcript hash shared by the two parties. It constructs two initialized ARM states, one for each role. The writer returns success and its 48 output bytes equal the reader’s input. The reader then returns the writer’s public key, and both sides commit identical chaining keys and transcript hashes. The 48-byte record carries a 32-byte public key and a 16-byte authentication tag for the empty handshake payload.

`DALEK_RFC7748_ALL_PEERS` identifies the linked ladder’s numerical result with HOL Light’s RFC 7748 function for every pair of 256-bit input words. Its proof handles the high-bit mask, field reduction and the zero-coordinate branch. `DALEK_HONEST_SHARED` proves that the secret is equal and nonzero for any two private inputs when the exchanged peer keys are their actual public keys.

```sh
python3 experiments/static-sha256/check_handshake_agreement.py "$ELF" --tools "$HOL_TOOLS" --timeout-seconds 108000
```

The native vector harness compares the candidate’s output across the nineteen noncanonical encodings and their high-bit aliases, using two different private keys. It also checks the last canonical field element and its high-bit alias.

```sh
python3 experiments/static-sha256/check_dh_vectors.py "$ELF" --qemu qemu-aarch64 --peer-aliases
```
