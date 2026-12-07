# Authenticated sender exit on two refused Nitro epochs

Both roles received authenticated readiness zero, waited on the credentialed client process descriptor after the absolute receipt gate, and observed it readable. The kernel returned one ready descriptor on each singleton read set. Both addressed outputs were empty, and neither enrolled receiver issued an output syscall. The cover ran its sealed dummy decoder and withheld its publication slot. [Signed pair](pair.json) · [Genuine capture provenance](genuine-supervisor.json) · [Cover capture provenance](cover-supervisor.json)

| Role | Enrolled client PID | Received pidfd | Initial timeout (ns) | Kernel-reported time remaining (ns) |
| --- | ---: | ---: | ---: | ---: |
| Genuine | 14 | 11 | 250,000,000,000 | 249,996,530,718 |
| Cover | 14 | 12 | 250,000,000,000 | 249,999,998,511 |

The client and EIF were unchanged from the earlier refused pair; this supervisor also joins the authenticated sender on a zero receipt. The kernel return records descriptor readiness. The reported remaining timeout describes each captured wait. [Earlier refused pair](../confirmed-gate-refused-fixture/pair.json)

## Reproduce

Unpack each role archive into the same directory, supply the enrolled binaries and EIF, and run the verifier from the revision in the capture provenance.

```sh
p=proof/v3-oblivious-inference
f="$p/both-receipt-wait-refused-fixture"
for role in genuine cover; do tar -xzf "$f/$role.tar.gz" -C "$bundle"; done
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" "$bin/nitro-client" "$bin/mailbox-encode" \
    --require-private-notification --require-closed-source --require-prearmed-output --require-guard-pipe \
    --require-receipt-timer --require-request-release-samples --require-owner-admission-helper \
    --require-owner-decision-read --require-both-receipt-wait --candidate-profile allocation-free-withheld-recipient-v1 \
    --fixture-case refused65 --private-record "$f/refused65.record" --reference-binary "$bin/v3-verified-recipient" \
    --addressed-exit-helper "$helper" "$bundle/genuine" "$bundle/cover"
```
