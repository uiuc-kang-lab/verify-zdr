# Releasing an ideal response length after its public header

The public schedule obtains an honest responder's body length from the four-byte header actually emitted by the registered source scheduler. The ideal producer retains the private answer and its authorized length. Neither is an argument to the public writer. A caller cannot test guessed lengths against the model result through this interface. [Verified board and private owner](scheduled_ideal_release.rs) · [Original private model completion](ideal_private_completion.md)

Enrollment reads the original scheduler's attempt-to-context map. Owners may be admitted in a different order from their original context registration. Each successful enrollment binds that attempt to one worker for the board's lifetime. The trusted session registrar associates the physical worker and approved dummy peer with that connection. Reusing a context, worker number or attempt is refused, even after cancellation. Private request IDs may coincide. Calling the original scheduler's addressed server write returns the actual transferred bytes. Only a positive write accepting the fourth byte of a response header supplies a length witness. The header encodes the complete ciphertext length. Subtracting 26 accounts for the record envelope and authentication tag. An interruption, truncated prefix, different phase or subsequent body write supplies no new witness. [Checked source writer](scheduled_ideal_release_header.rs)

The board issues one affine permit for the live addressed owner and marks its row spent. Cancelling a waiting row prevents later issuance. A wrong worker cannot cancel it. Each operation preserves every other row. The public dummy responder consumes the matching permit and calls the existing Noise response operation with its body length. A foreign permit causes no write. Ordinary safe Rust creates a fresh lifetime for the board together with its source scheduler. Their handles cannot cross another board instance.

This component obtains the complete length only at the fourth accepted byte. The negotiated cap determines two, three or all four header bytes before that point. Where the next byte still varies, constructing it from the ideal world's permitted information remains an obligation. Identifying the correct physical owner and source connection, and proving joint feedback and model agreement under the deployment law, also remain open. The ordinary source is driven alongside the ideal session for this conditional comparison. [Public prefix from the negotiated cap](public_response_header.md)

## Replay

The executable fixture prepares two source response writers using the repository's scheduler and an inspectable reference backend. Their preselected public test ciphertext lengths are 31 and 26. Two separate local Noise sessions then run concurrently and use the same private request ID. One producer computes the one-token Qwen result `Hello`. The other rejects its malformed request. Only their corresponding public-header events give the dummy responders their body lengths, five and zero. The fixture checks both private answers, both public response frames and both SHA-256 receipts. It uses the local binding-marker issuer. A separate scheduler replay tests interrupted writes, later retries, truncation and cancellation. [Concurrent Noise fixture](scheduled_ideal_release_vectors.rs) · [Source transfers](scheduled_ideal_release_header_vectors.rs)

Run from the repository root with the pinned compiler and packed BF16 checkpoint.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_scheduled_ideal_release.py --weights /path/to/weights.bf16 > /tmp/scheduled-ideal-release.json
cmp /tmp/scheduled-ideal-release.json proof/ideal-attestation/scheduled_ideal_release_evidence.json
```
