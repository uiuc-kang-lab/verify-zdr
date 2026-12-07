# One public operation for distinct private client records

The opt-in origin accepts an attested Noise session on guest port 5123. The
private caller verifies the origin's enrolled PCRs, executable digest, and the
private-ingress deployment identity before reading its 65-byte local record.
Multiple records, including refused ones, use the same endpoint, command and
wire format. The untrusted relay handles public attestation and ciphertext.

The origin passes the authenticated 65-byte body directly to the genuine
client's private stdin writer. The authenticated notification and gate exit
determine whether the result can be released. The origin delivers four
validated physical slots to its existing recipient process over their inherited
private socket. The recipient verifies the origin's evidence, epoch and
ciphertext binding. Success requires slot validation, the encrypted recipient
ACK and successful recipient exit. The acquisition path also completes its
existing authenticated service exchange. The private submitter receives a
one-byte encrypted status. On an ordinary completed session the public
transport receipt is the hash of the encrypted response. The endpoint accepts
anonymous submitters who authenticate the guest. A submitter can learn only
the status of its own live submission through this interface.

The length of a conforming encrypted request is 90 bytes. A complete encrypted
response is 27 bytes both on delivery and on a reported acquisition failure.
An invalid authenticated public width is rejected before dispatch. The
qualification guest's public selector, expected latch value and fixture-answer
comparison are absent from this candidate. The actual stage mask, authenticated
notification and gate exit checks still run. A successfully delivered empty
result and a successfully delivered nonempty result produce the same private
completion byte. Caller plaintext stays on its trusted device and inside the
guest trust domain; running the caller on the untrusted relay would change
that custody assumption.

## Build and verification

Run `build_private_ingress.sh NEW_OUTPUT_DIRECTORY` for a staged release build
and the encrypted socket tests. It also checks the compiled origin's pointer forwarding under the x86-64 callee-saved register convention. It uses the pinned build container and an
independent source checkout. Both binaries are produced in the output
directory. The checked origin SHA-256 is
`1f883a0341538c7cadefc3ce3fa6dae339fd6270c97f9a775d714809626d96a1`.
The combined-client image now has its own enrollment, and both synthetic
fixture runs passed independent offer verification. The relying party needs
the expected image measurements and executable digest from a trusted source. After enrollment, the private caller's
invocation follows.

```sh
private-ingress-client RELAY_ADDRESS EXPECTED_ORIGIN_SHA256 PCR0 PCR1 PCR2 < record65
```

The socket tests use real Noise and a local test evidence authority. They
check three distinct same-width bodies byte for byte at callback entry, all
four outbound frame widths, the 27-byte response and the hash of its exact
ciphertext. They reject a corrupted request tag, the wrong executable policy,
a short body and an oversized body. A delivery error yields a private zero
status at the same response width. The production client uses Nitro verification.

The request-to-callback binding uses the existing checked channel effect
contract. Successful service processing connects the decrypted body's slice
after its nine-byte header to the handler invocation; the candidate converts
this slice to a borrowed fixed array. The same array reaches the private
writer, with admission left to the enrolled client. The reduced target now
has multiple private records at one public operation. The full proof still
needs the actual host timing, scheduling and joint count law for a private caller. The historical signed fixture
guest and replay continue to use their public selector.

[Two non-debug hardware captures and replay](private-ingress-fixture/README.md) ·
[Checked channel effects](../../tee/boundary/src/effects.rs) ·
[Ingress and private delivery](stage_private_ingress.py) ·
[Historical fixture scope](public-fixture-input.md)

## Enrolled recipient slot validation

On the enrolled private-ingress origin, the addressed recipient executes 27,784 instructions from the fixed-width handler check through setting the acknowledgment and rejoining the response encoder. It reaches its aggregated slot-validity branch at instruction 27,764. A symbolic replay gives all 4,480 slot bytes independent values, checks each instruction address and effective memory address, and follows the accepted edge at that branch. The same trace runs without a forced branch for empty and three-byte valid transcripts. Changing the acknowledgment store to zero fails the check. The interval assumes the authenticated request width, initialized callback state, ordinary one-byte response capacity and the specified caller layout. Transport authentication, response encryption and rejected slot records are outside this interval. [Compiled recipient replay](check_private_recipient_slots.py)

After the private origin accepts the credentialed notification, its compiled `acquire` caller, clock conversion and pidfd wait wrappers take 256 instructions through entry to `stage_slots` on ordinary successful grants. The replay carries an arbitrary marker bit, checks both child handles and the two poll timeout arguments, and recovers that same bit in the native slot-stage argument. Gate exit 0 matches marker 1, and exit 65 matches marker 0. A mismatched normal exit reaches rejection at instruction 212. The accepted instruction and effective-address trace agrees for both markers, including readable pidfds with and without hangup. The counts exclude libc clock and poll instructions and the standard child-reap callee. [Post-notification native replay](check_private_notice_stage.py)

At matching post-notice instruction occurrences the paired prefix theorem proves equal selected parent work. Each side's remaining parent count is exactly the work outside the checked instruction projection. When the same capture spans slot staging, the later recipient acknowledgment and the parent wipe, the identified recipient-domain floor increases from 34,953 to 35,209 instructions, plus the post-notice work outside the projection. A separately qualified service transport route contributes at least 45,026 more. [Paired prefix and physical count theorem](private_notice_window.rs)
