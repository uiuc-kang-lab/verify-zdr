# Rebuilt x86 V2 image and December 3 hardware replay

The x86 image builder assembled the campaign bootstrap, the service
restored from the checked-in compressed ELF, the model weights and the
deployment manifest. Its 1,210,526,192-byte output had SHA-256
`c3eeb6cad175989c9f6a1907ba2f9792aaebd1fa4d8900c6fb4e9cd877588a52`.
The Nitro CLI measured the rebuilt file. The independent section and
customer-file replay reproduced the existing image receipt, including
PCR0–2 and CRC. The fixed-profile selector also reproduced its checked-in
receipt. [Build output](build.json) · [Nitro measurements](describe.json)
· [Independent image replay](image-replay.json)

The stock native client and relay ran one public two-token exchange
with a freshly launched non-debug Nitro enclave. The client returned
`Hello!` for `hello`. The captured receipt matched the response
ciphertext. The host recorded 22 socket returns, terminated the enclave
and restored the original huge-page allocation. [Hardware lifecycle](session/result.json)
· [Wire summary](session/summary.json) · [Original returns](session/socket-returns.json)

The padded offer verifier was rebuilt offline from the repository's
padded-only verifier source. Its configuration and Cargo.lock digests
match the archive. This build produced executable digest
`314c39036023a8f351f291633ee08af6a11b6129a2b86a81c96355086f4bf25a`;
the historical verifier pin starts with `5b4ca10b`. Replay used the
new executable with its own digest. It verified both this run and the
archived native-client session at their recorded clock windows, bound
each signed module ID to its launch and rejected both swapped challenges.
The module-observer build reported 755 verified obligations.
[Verifier build](verifier-build.json) · [Paired replay](session-replay.json)

The archive is evidence for a single additional real execution of the
public fixture. It carries no operator release endorsement, independently
qualified timing distribution, ideal-arm probability law or reviewed
application threshold. The replay commands for the image and native
client are in the [x86 proof instructions](../README.md). Select this
`session` directory for the first archive and `native-client-session`
for the second.

## Candidate identity inventory

The [inventory](inventory.json) binds the actual rebuilt release files to the
selected native profile, the measured EIF contents, and the verifier used in
the successful hardware session. It also identifies the library and executable
from the strict x86 controller fixture. Production simulator installation and
operator signatures are separate release qualifications.

```sh
python3 -B proof/padded-x86-nitro/rebuild-2026-12-03/inventory.py \
  "$REBUILT_BUNDLE" "$X86_CONTROLLER_BUILD/controller" > "$WORK/inventory.json"
cmp "$WORK/inventory.json" proof/padded-x86-nitro/rebuild-2026-12-03/inventory.json
```
