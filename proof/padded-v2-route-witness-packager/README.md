# Package a signed V2 serial route witness

Run this Linux helper after acquiring the operator-approved installation,
the protected capture and the observer's readiness, stopped-capture and
retirement endorsements. It packages exact existing files for the release
checker. Keep the package with the trusted release reviewer.

Prepare a JSON descriptor with two objects, `enrollment` and `files`.
Use the same `enrollment` that the release witness specifies. It contains
`address`, `launch_id`, `port`, `relay_pid`, `relay_start_ticks`,
`enclave_cid`, `expected_operator_spki`, `expected_observer_spki` and
`challenge`. Use the original independently authorized identities and key
pins. Each value in `files` is an absolute source path or a path relative
to the descriptor's directory.

| Stage | Required file roles |
| --- | --- |
| Approved installation | `client`, `policy`, `policy_signature`, `operator_key`, `observer_key`, `installation_signature`, `launch` |
| Protected stop | `socket_returns`, `serial_capture`, `observer_signature` |
| Original lease and readiness | `launch_claim`, `readiness_before`, `readiness_running`, `readiness_statement`, `readiness_signature` |
| Retirement | `retirement_inventory`, `retirement_signature` |

If the stopped endorsement included an original nomination, also supply
`authorized_pending` or the `authorized_return` and `response_frame` pair.
[Route witness format](../padded-v2-serial-release-bound/README.md#signed-release-review)
· [Readiness and inventory provenance](../padded-native-serial-launch-readiness/README.md)
· [Lease and retirement](../padded-native-serial-launch-custody/README.md)

Choose a new package path beneath an existing private directory owned by
the caller.

```sh
python3.11 -B proof/padded-v2-route-witness-packager/pack.py \
  "$PROTECTED_SOURCE_DESCRIPTOR" "$PRIVATE_PARENT/route-package"
```

The command prints the digest to use as `serial_witness_sha256` in the
release manifest. The directory contains the canonical witness request
and each original file under its SHA-256 name, with owner-only access.
The verifier uses the staged snapshots and checks that readiness and
retirement name the same original lease. The directory is published
atomically after verification. An existing destination is preserved.

This is offline custody replay. Live acquisition, independently
authenticated inventory order, exclusive deployment custody, the actual
real and ideal laws, and their numerical pricing remain release
qualification inputs.

```sh
python3.11 -B -W error::ResourceWarning -m unittest discover \
  -s proof/padded-v2-route-witness-packager
```
