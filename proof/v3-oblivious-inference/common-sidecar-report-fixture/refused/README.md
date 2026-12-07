# Refused cover with a 49-byte decoder completion record

The supervisor recorded the receipt bit, decoder PID, exit status, observed gate, begin and end clock samples, and 16-byte record in one 49-byte network-order report. The authenticated receipt was 0. After the receiver waited on the sender pidfd, it published one 16-byte record into the shared sidecar slot. The consumer took that record and the sealed decoder returned 0 answer bytes with exit code 65. The record was `56334131000000000000000000000000`. The supervisor observed 3,446 ns from its gate observation to publication and 724,386 ns from publication to take. These host clock samples describe this capture. [Slot and raw transfer](completion.json) · [Signed replay](cover.json) · [Capture provenance](cover-supervisor.json)

The cover used the enrolled one-byte admission helper on a 65-byte private record and the allocation-free withheld client. Replay checked the authenticated pidfd wait, decision read, release sleep and common decoder slot. [Admission helper](owner-encoder.json)

## Reproduce

Unpack the original role archive. Use the enrolled binaries and EIF at supervisor and replay revision `53841279f2d5e5ebb5986a464246b29078a66697`.

```sh
p=proof/v3-oblivious-inference
f="$p/common-sidecar-report-fixture/refused"
tar -xzf "$f/cover.tar.gz" -C "$bundle"
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" "$bin/nitro-client" "$bin/mailbox-encode" \
    --candidate-profile allocation-free-withheld-recipient-v1 --fixture-case refused65 \
    --private-record "$f/refused65.record" --reference-binary "$bin/v3-verified-recipient" --addressed-exit-helper "$helper" \
    --require-private-notification --require-closed-source --require-prearmed-output --require-guard-pipe \
    --require-receipt-timer --require-request-release-samples --require-owner-decision-read --require-owner-admission-helper \
    --require-both-receipt-wait --require-sidecar-slot --require-common-sidecar-report --require-combined-publication-timer --single-role cover "$bundle/cover"
```
