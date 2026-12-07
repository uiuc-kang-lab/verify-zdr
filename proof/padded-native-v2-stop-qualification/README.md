# Independent endorsement of a protected native V2 stop

The verifier checks the operator signature over the pinned native V2 policy and checks the retained x86 client against that profile. It snapshots both public keys, compares their SPKI fingerprints to independently supplied pins and requires distinct signing components. It verifies the observer’s detached signature over a canonical statement binding the exact socket prefix and protected event journal, the observer source profile, the original monotonic stop sample and the independently enrolled session. The signature purpose is specific to stopped prefixes. [Qualifier](qualify.py) · [Native profile approval](../padded-native-v2-qualification/check.py)

The session address and launch ID come from trusted custody. Supply the enrolled challenge when its full value is available from that custody. An earlier cut can use the address and launch ID alone, and replay still records how much of the challenge the socket log reached. A pending invocation and a returned invocation yield different signed statements. A pending send records the earliest possible delivery, while the socket transcript and notice reader supply evidence for calls and notices actually observed. Missing notices and service confirmation remain unresolved. [Stopped prefix replay](../padded-native-v2-stop-capture/README.md)

Use the same input files and independent pins for both operations. `prepare` creates the protected statement for the observer to review and sign with the existing detached SHA-256 signature format. `verify` reconstructs that statement, checks the detached signature and creates a protected verification receipt. Each output path must be new and is created with owner-only permissions. The records contain private enrollment and observation data.

```sh
python3.11 -B proof/padded-native-v2-stop-qualification/qualify.py prepare \
  --client "$CLIENT" --policy "$POLICY" \
  --operator-key "$OPERATOR_KEY" --expected-operator-spki "$OPERATOR_SPKI" \
  --observer-key "$OBSERVER_KEY" --expected-observer-spki "$OBSERVER_SPKI" \
  --socket-returns "$SOCKET_PREFIX" --event-journal "$STOP_JOURNAL" \
  --address "$ADDRESS" --launch-id "$LAUNCH_ID" --output "$PROTECTED_STATEMENT"
```

Add `--challenge "$CHALLENGE"` when available. For the verification command, use `verify`, add `--observer-signature "$OBSERVER_SIGNATURE"` and set `--output` to the new receipt path.

The endorsement records the selected operator-approved profile and the reached stopped observations. Live deployment evidence still requires an actual trusted x86 capture and an independent observer who verifies custody and the reported stop before signing. The local replay uses ephemeral keys and retained fixtures.

```sh
python3.11 -B proof/padded-native-v2-stop-qualification/check.py
```
