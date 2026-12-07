# Retained ARM64 service for cancellation verification

A clean checkout can restore this unsigned service and replay the cancellation check without the original VM’s build cache. The archive contains one ELF. Its SHA-256 is `b200063f434a9eef2ecd32ea1501d155d26c2beaa57f830451ff653ef6220e18` and its length is 10,451,648 bytes. The compressed archive is 2,421,816 bytes. The original rebuild receipt identifies the service, its staged source and compiler. [Compressed ELF](nitro-service.xz) · [Original rebuild receipt](../padded-cancellation-observer/rebuilt-machine-evidence.json)

From the repository root, choose an unused output path in an existing directory. Restoration requires Python 3 with XZ support on a filesystem that supports hard links.

```sh
python3 -B proof/padded-cancellation-successor/restore.py /tmp/nitro-service-successor
```

The restore tool checks the compressed digest, the pinned selection receipt, the expanded byte count and the full ELF digest before installing the executable. On a native AArch64 Linux host with GNU binutils and strace, replay the linked cancellation callback and compare the complete result.

```sh
python3 -B proof/padded-cancellation-successor/validate.py /tmp/nitro-service-successor > /tmp/successor-runtime.json
cmp /tmp/successor-runtime.json proof/padded-cancellation-successor/runtime-evidence.json
```

The verifier checks the selected callback bytes and linked poll target. Its direct and checked harnesses each exercise idle, readable, half-closed, closed, ignored and invalid descriptors. Across the twelve calls it checks the returned classifications, masks and cancellation decisions. The recorded native results reproduced from the restored archive. Two independent controls rejected a changed executable and another build. The historical verifier also rejected this successor when asked to test the original selection. [Native verifier](validate.py) · [Runtime receipt](runtime-evidence.json) · [Formal observer proof](../padded-cancellation-observer/README.md)

Two builds in empty target directories reproduced every byte of the archived ELF. To repeat the source build on the qualified AArch64 host, use its pinned Rust 1.100.0 toolchain, offline Cargo registry, Verus checkout, Docker image and recorded host tools. The container uses the original build paths and runs without network access. The output directory must be new. [Rebuild recipe](rebuild_successor.py) · [Tool hashes and build receipt](build-evidence.json)

```sh
python3 -B proof/padded-cancellation-successor/rebuild_successor.py /tmp/new-successor-build > /tmp/successor-build.json
cmp /tmp/successor-build.json proof/padded-cancellation-successor/build-evidence.json
```

The earlier unsigned service was 10,451,688 bytes with SHA-256 `0fb8a980070920b3721d8c250c9006bc05104b7bde60f9d448219c04808d536e`. Its original unsigned EIF, with SHA-256 `ea227364f57883eb9ff1643767e140c4cb8e6b049844706b4f3caddd42ee3fcc`, contained that exact service at `rootfs/service`. A recovered copy of either would permit historical replay. The retained successor provides its own binary evidence now. Selecting it for a release requires its own image measurements, approved package and fresh witnessed Nitro session. [Historic EIF inventory](../padded-arm64-eif/evidence.json) · [Release inputs and evidence](../../assurance/RELEASE-EVIDENCE.md)

## Native stream-loop transitions

The successor's request reader and framed response writer now have their own
instruction checks. For the 16,425-byte request, four-byte header and
61,470-byte ciphertext, the caller passes the buffer at the current offset
and asks for the remaining bytes. Given the linked adapter's modeled tag
and a legal returned count, the checked instructions advance by exactly a
positive count, retry an interruption at the same offset, and stop on
zero progress or error. Completion requires reaching the frame extent.
Each loop rejects a control that treats zero progress as completion.
[Successor checker](check_io.py) · [Solver results](io-evidence.json)

These are statements at the loop entry and return boundaries. They assume
the specified frame extent and register inputs, the ordinary returning ABI,
and the adapter's tag and byte-transfer contracts. The checker also follows the call from the native model service into
`Ready::serve`. Within that function, every path to the producer must pass
the complete-read gate and the successful packet-open return. Every path to
the frame writer must pass the successful seal return, and receipt checking
requires the writer’s success return. This uses the ordinary callee ABI,
the linked operations’ status encodings and a nonreturning final Rust bounds
panic. Host scheduling, peer visibility and the callees’ cryptographic
behavior require separate evidence. The checker uses GNU AArch64 binutils and the existing
[bit-vector model](../padded-service-request-read/loop.py). The optional
`--launcher` receives the solver path and its arguments for installations
where Z3 needs a different runtime.

```sh
python3 -B proof/padded-cancellation-successor/check_io.py "$SERVICE" "$Z3" --client "$CLIENT"
```


Supplying the selected client also checks its linked TCP reader and the
call from the request path. The caller passes the response cap plus 34
bytes and branches on the returned Boolean. At the padded width of
61,474 bytes, the reader accumulates partial positive returns, retries
interruptions at the same offset, returns false on early EOF or error,
and returns true on receiving the final byte. The three client controls
alter zero progress, loop termination, and retention of earlier bytes.
The result assumes the linked TCP and status adapters implement their
byte-count and tag contracts. [Client selection](../padded-client-successor/README.md)

The client receipt check follows the selected request function into
`receipt::deliver` and back to its private result copy. Every route to that
copy passes the successful delivery return. The delivery success block
requires the packet-open and unpack success branches, followed by the
receipt writer’s success return. The client passes the ciphertext after the
four-byte response header to its SHA-256 adapter, then passes the resulting
32-byte digest to its TCP frame writer. The solver checks the four-byte
header and 32-byte digest loops at every legal cursor, including partial
writes and interruptions. The writer-failure path clears the destination
and returns a failure tag. This establishes a local write condition for
the private copy. Remote receipt confirmation, availability, the adapters’
cryptographic correctness and scheduling remain separate obligations.
[Successor checker and receipt](io-evidence.json)

At the other endpoint, the successor service reads the four-byte receipt
header and accepts declared lengths from 1 through 32 for the body read.
A short declared length is consumed and rejected. Confirmation requires a
32-byte declaration and agreement of all four 64-bit words with the hash of
the retained response ciphertext. Z3 checks the header guard on all 32-bit
values and the read loops at every admitted body width. The service caller
maps the returned Boolean to status 2 (refused) or 3 (confirmed). These are
local service results under the stream, memory, hash and ABI contracts.
An observer may stop between the client's local write and this service
decision. [Both endpoint results](io-evidence.json)

The delivery routine copies the eight identifier bytes supplied by the
caller into its pending-response descriptor. In the response branch of
the linked unpacker, each of the eight byte-equality edges is necessary
to reach the response copy. This uses distinct valid buffers and the
callee memory contracts that preserve the descriptor until unpack.
The selected client source passes an all-zero eight-byte identifier on
every request. Matching those bytes can reject a conflicting identifier.
Distinguishing two honest workers requires the channel and socket binding
even when both checks pass. The caller’s pending-state provenance across
the full native session remains open. [Checked comparison and call sites](io-evidence.json) · [Selected client request path](../padded-arm64/request.in)

Four adapter functions in this service have the same linked addresses and
complete instruction bytes as in the historical I/O receipt: VSOCK read,
VSOCK write, errno conversion and `io_step`. The checker extracts each body
from the selected successor's executable segment and checks both VSOCK calls
to their named socket and errno targets. The historical seven adapter cases
ran on the earlier binary. The body comparison narrows the remaining
correspondence work to dependencies such as the socket library, error tables,
the ABI, and kernel behavior for these calls. [Historical cases](../padded-service-request-read/README.md) · [Successor body identities](io-evidence.json)

On the service, the linked VSOCK wrappers and status converter preserve a
successful libc socket count, including zero. On libc failure they read
the thread’s errno and use the compiled Rust error-kind table. Checking all
133 entries of the errno conversion table and all 122 entries of the
kind table identifies errno 4 as the sole interrupted result. Out-of-range
values take the compiled defaults. This binds the native progress, retry
and failure tags used by the loop checks. It assumes an ordinary returning
libc call with valid thread-local errno on failure, correct AArch64 ABI and
memory semantics, and a valid registered Unix decoder at the indirect
call. The four linked service copies and the single client copy produce
identical classifications within each executable for every 32-bit input.
Consequently the registration may change between equivalent tables. The
initial ELF slot in each endpoint points to a distinct default decoder
that always returns kind 43, even for errno 4. The wrapper checks or
installs its Unix table on failure before calling the classifier. [Adapter path and table check](native_status.py)

The checker scans the executable load segments for every immediate AArch64
branch or call to the registration setter. It traces the table argument
backwards through each caller's control flow, including both conditional
successors and AArch64 call clobbers. All 26 service sites select one of
the four verified Unix tables. All 33 client sites select its one verified
Unix table. Replacing a direct caller's table argument with the startup
table fails the check on each endpoint. This covers ordinary function
entry and return, with valid ABI-preserved registers. An indirect call
with a forged argument, an independent store to the slot, or modified
table memory falls outside this argument. [Registration checker](registration.py)

The corresponding client check covers both TCP directions. The client's
standard-library wrapper encodes errno directly and uses its own registered
kind table. Its success path preserves the original count. Among all 32-bit
errno representations, only 4 produces the interrupted tag, assuming the
same ABI, memory and decoder-registration contracts. Thus the endpoint
checks agree on the meaning of zero, a positive count, an interruption
and a hard error at the libc return boundary. They impose no failure rate
or distribution of return sizes. [Both endpoint classifications](io-evidence.json)

The linked libc paths in both binaries carry the file descriptor, buffer,
requested length and flags to the AArch64 Linux `recvfrom` and `sendto`
instructions. For the ordinary syscall result, the error check accepts
exactly the 64-bit signed range −4095 through −1 as errors. Z3 verifies
this range against the decoded carry and zero flags. Errors write the
negated value to thread-local errno and return −1 to the wrapper. Other
values pass through. Linux supplies the contract that a successful count
fits the requested buffer.

Musl’s cancellation point matters here. Cancellation can enter
`pthread_exit` or return error 125 before the socket syscall. It can also
intercept a kernel interruption after the syscall. Thread exit supplies no
returned application event. A disclosure that counts only kernel syscall
returns therefore cannot by itself account for every source-level socket
outcome. These paths assume the platform’s thread-local state, syscall ABI,
and nonreturning thread exit. [Decoded syscall and cancellation paths](socket_syscall.py)

The client request encoder takes a UTF-8 prompt and a native token count.
For all 64-bit lengths and counts, its decoded conditional comparisons
take the allocation branch exactly when the prompt has at most 16,384
bytes and the token count lies in 1–256. On rejection it returns an error
tag. Given a successful allocation, valid buffers and ordinary memcpy
semantics, it writes `ZNR1`, the four-byte big-endian token count and the
prompt bytes. The CLI checks the returned tag before its request call
and passes the encoded pointer and length on success. The SMT control
that drops the nonzero-token condition admits a counterexample. This
binds the request-admission distinction to the measured client. Its
probability, timing, and the simulator's preceding authorized history
still depend on the deployment. [Measured encoder](request_encoder.py) ·
[Application admission theorem](../padded-request-presence-test/README.md)

At the CLI's prompt-read return, the error branch bypasses UTF-8 validation.
On success the client passes the returned pointer and length to the linked
standard-library validator. Its success record passes the same slice into
the encoder. The selected client and service each contain all 156 proven
validator instructions up to relocation of the class-table address. The
checker decodes that address separately in each ELF, verifies the 256
class bytes and compares the remaining instruction bytes against the
machine proof. This transfers the validity and result-slice conclusions
under the reference proof's valid-memory assumptions. The client loads
the table address using two instructions where the reference uses a NOP
and one address instruction. Timing and intermediate observations of
those instructions still belong to the selected executable.
[Endpoint relocation check](prompt_utf8.py) · [UTF-8 proof receipt](../model-decoder/input-utf8-evidence.json)

Before validation, the measured client reads stdin into one allocation of
16,385 bytes. Each read receives the unused suffix. A positive count
advances the cursor, errno 4 retries with the same cursor, and a zero
return closes the descriptor and returns the filled prefix. At exactly
16,384 bytes the client must still read once more to distinguish EOF from
an oversized prompt. Reaching 16,385 bytes, overreporting the supplied
span or returning another errno takes the error path. This transfer of
the bounded-reader invariant assumes ordinary allocation and valid file
read memory effects. Its stdin reads use Linux AArch64 syscall 63 through
the checked cancellation point, so the proof of returned outcomes
makes no assumption that a pending read must return.
[Native prompt loop](prompt_read.py) · [Source invariant](../../tee/boundary/src/prompt.rs)

The measured client's two caller control-flow graphs connect prompt acquisition
to the session approval path. Every ordinary return from `connect_nitro`
passes one of three writes of the result tag. Two write the rejection tag 2.
The remaining write uses the finish-client tag after the evidence verifier,
policy check, initiator constructor, handshake initiation and handshake finish
have passed their return checks. In the CLI, both the stdin acquisition
and the private prompt read require the non-rejection edge for that returned
session. The private read also requires successful duplication of descriptor
zero. The checker tests each required edge by removing it and computing
reachability from function entry. It treats process exit and allocation
failure as nonreturning, assumes ordinary AArch64 call and memory semantics,
and relies on the called verifier and handshake routines for the meaning of
their results. This proves the order of these explicit CLI operations.
[Control-flow proof](prelude_guard.py) · [Checked result](io-evidence.json)

The policy return gate requires low byte 255. The selected policy routine
checks nonempty and equal platform and measurement slices, the debug flag,
the platform-specific boundary and TCB rule, four 32-byte deployment digests,
and the evidence binding. The checker matches its complete instruction
sequence, including every byte of the Nitro platform identifier. Z3 checks
progress and exit of the two slice loops and proves that the chained
condition flags in the digest routine compare all 256 bits. This addresses
the allowlist decision on valid in-memory policy and claims records. The
provenance of those records, including certificate and clock validation,
remains a separate obligation.
[Measured predicate](policy_guard.py) · [Source allowlist](../../tee/boundary/src/policy.rs)

The same retained ARM64 client constructs three hash inputs before it starts
Noise. The instruction check covers all three constructors and their read-only
domains. The 106-byte padded configuration input ends with the two offered caps
in big-endian order. Its SHA-256 must match all 32 bytes of the offered
configuration digest. The 159-byte deployment input contains the four offered
digests in order. The 161-byte channel input contains the challenge, offered
responder key and resulting deployment hash after the binding domain and Noise
suite name.

The caller passes the decoded evidence slice to the verifier. Its success path
passes the verifier's claims, copied report binding, offered deployment and
computed binding to the policy routine. Successful policy approval is required
before the caller passes that same computed binding and offered key to the
initiator. The checked control-flow graph requires entry through the nonce-copy
and offer-decode blocks and verifies each fall-through from decoding to
initiator construction. This uses the callee contracts for challenge generation,
the decoded offer, SHA-256 and evidence verification, and the ordinary AArch64
ABI and valid live storage. The result qualifies the retained ARM64 development
client. The first V2 qualification profile selects the native x86 client.
[Operand checker](approval_binding.py) · [Verification receipt](approval-binding-evidence.json) · [Selected profile](../padded-admitted-dialogue/README.md)

Replay the operand check on the restored client with AArch64 GNU binutils.
This inspection uses no SMT or fresh build.

```sh
python3 -B proof/padded-cancellation-successor/approval_binding.py "$CLIENT" > /tmp/approval-binding.json
cmp /tmp/approval-binding.json proof/padded-cancellation-successor/approval-binding-evidence.json
```
