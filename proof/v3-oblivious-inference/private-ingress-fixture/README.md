# Private-ingress hardware qualification

This enrollment packages the private-ingress origin, the inline response-buffer
client, the fixed reader, the native publication stage and the balanced gate.
The origin/recipient and Qwen occupy independent non-debug Nitro guests. Their
PCR policies are checked separately. The origin and its addressed recipient
share one measurement and communicate over a private inherited socket.

Build the origin, private caller and offline origin-offer verifier with
`build_private_ingress.sh`. Package the origin using
`build_recipient_origin_eif.py --stack-response-wire` with the enrolled service
EIF, combined client, balanced gate and pinned service policy. Its output must
match `guest-image.json` before collection. The capture entry point is
`private_ingress_hardware.py SERVICE_EIF ORIGIN_EIF CALLER OUTPUT --extra-cpus CPUS --fixture admitted`;
repeat with `refused` and a fresh output directory. Both calls require the
exclusive development Nitro pool. Only the two checked-in public records may
be used in this development collector.

The development host runs the caller and chooses its synthetic input. The
guest receives a single 90-byte encrypted request at the same port and cannot
use a public fixture argument. Hardware qualification of these records does
not establish private caller-device custody for the development experiment.

In the existing proof container run
`check_private_ingress_hardware.py ORIGIN_OFFER_VERIFIER FRAMED_SERVICE_OFFER_VERIFIER`
with the checked-in archive or supply `--archive DIRECTORY`. Set the Verus
environment with `source scripts/env.sh`. Both approvals verify the signed
offer's challenge, endpoint key, deployment, Nitro chain and PCR policy at
capture time. The replay checks the signed module IDs against the host's two
launches, the public message widths, the ciphertext receipt, and the host's
record of successful authenticated client completion. That last status is
reported by the live private caller. The offline verifier has no session keys
and the guest emits no signed completion binding the two service epochs.

Both synthetic submissions completed on fresh guest pairs. The two live
private callers each decrypted status one, and independent replay accepted
four distinct signed Nitro module IDs, with distinct challenges and responder
keys for each role in the two runs. Both captures carried a 90-byte request,
a 27-byte response and a 32-byte ciphertext digest. The checked-in wire digests
also bind every archived first and second handshake flight and request.
Changing the trusted executable, PCR or challenge fails origin verification.
Both captures restored the original CPU pool, online CPUs and hugepage counts.

The fixture names describe the public input files used by the development
caller. The status confirms addressed transfer and validation of the private
slots. The host evidence does not reveal the slots or their contents. Neither
capture measures the adversarial distribution of retirement counts or time.
