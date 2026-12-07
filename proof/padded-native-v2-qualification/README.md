# Operator policy and observer endorsement for native x86 V2

This offline check selects the client and policy digests used by the native x86
V2 launcher. It verifies the operator's detached OpenSSL SHA-256 signature on
that exact policy. The approved policy carries the measured service digest,
model and tokenizer identities, and PCR0–PCR2. The checker compares those
fields with the selected image record and binds them to the supplied session.
[Native V2 launcher](../../tee/release/run_padded_v2.py) · [Image evidence](../padded-x86-nitro/image-evidence.json)

Supply separate, trusted public keys for the operator and observer and
independently obtained SHA-256 fingerprints of their DER
SubjectPublicKeyInfo values. The checker requires distinct signing components.
It snapshots the client, policy, signature and archive before replay. The
native session checker replays the returned socket calls, verifies the
challenge-bound Nitro offer at every whole second in its recorded
verification window, checks the signed module ID against the recorded
launch, and compares the recorded client ownership at the inbound flights.
The witness statement includes both public key fingerprints, the operator
signature digest, all capture file digests, and the verified session result.
[Native session replay](../padded-x86-nitro/native_client_session.py)

The archive is the native client session directory from the existing capture
workflow. The operator signature is adjacent to the supplied policy as
`POLICY.sig`. The independently authorized observer reviews the canonical
statement and supplies a detached OpenSSL SHA-256 signature over its exact
bytes, including the final newline. Keep the statement, signature and
archive together for review.

Run with OpenSSL, Python 3.11 with the fixture dependencies, a qualified
Verus toolchain with its native linker, and an independently pinned
[padded offer verifier](../padded-packaged-offer/README.md).

```sh
source scripts/env.sh
args=(--client "$CLIENT" --policy "$POLICY" --archive "$SESSION"
      --operator-key "$OPERATOR_KEY" --expected-operator-spki "$OPERATOR_SPKI"
      --observer-key "$OBSERVER_KEY" --expected-observer-spki "$OBSERVER_SPKI"
      --verifier "$OFFER_VERIFIER" --expected-verifier-sha256 "$VERIFIER_SHA256")
python3.11 -B proof/padded-native-v2-qualification/check.py prepare "${args[@]}" > witness.json
python3.11 -B proof/padded-native-v2-qualification/check.py verify "${args[@]}" \
  --observer-signature "$OBSERVER_SIGNATURE"
```

The verified output describes the recorded session at its recorded date and
assumes the observer's host, capture, clock and key custody are trusted.
Its EIF identity comes from the pinned image evidence. Full EIF bytes can
be checked separately with the [measured image replay](../padded-x86-nitro/replay_image.py).
Production qualification requires actual operator and observer credentials
and a fresh authorized deployment session. The repository's native archives
are historical development sessions.

```sh
python3.11 -B proof/padded-native-v2-qualification/test_check.py
```

The tests use ephemeral credentials and a replay fixture to check the
signature and snapshot logic. The full replay uses the actual native
session verifier and Nitro attestation checks.
