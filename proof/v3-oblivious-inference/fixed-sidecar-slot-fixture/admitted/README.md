# Admitted cover with a fixed-width addressed sidecar slot

The authenticated receipt was 1. After the receiver waited on the sender pidfd, it published one 16-byte record into the shared sidecar slot. The consumer took that record and the sealed decoder returned 3 answer bytes with exit code 0. The record was `563341310000000200000011000001e8`. The supervisor observed 3,458 ns from its gate observation to publication and 180,051 ns from publication to take. These host clock samples describe this capture. [Slot and raw transfer](slot.json) · [Signed replay](cover.json) · [Capture provenance](cover-supervisor.json)

The cover used the enrolled one-byte admission helper on a 65-byte private record and the allocation-free withheld client. Replay checked the authenticated pidfd wait, decision read, release sleep and common decoder slot. [Admission helper](owner-encoder.json)

## Reproduce

Unpack the original role archive. Use the enrolled binaries and EIF at supervisor and replay revision `0bc8bb0f430be952d71bf4184ea2dc13d4cb6302`.

```sh
p=proof/v3-oblivious-inference
f="$p/fixed-sidecar-slot-fixture/admitted"
tar -xzf "$f/cover.tar.gz" -C "$bundle"
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" "$bin/nitro-client" "$bin/mailbox-encode" \
    --candidate-profile allocation-free-withheld-recipient-v1 --fixture-case boundary64 \
    --private-record "$f/boundary64.record" --reference-binary "$bin/v3-verified-recipient" --addressed-exit-helper "$helper" \
    --require-private-notification --require-closed-source --require-prearmed-output --require-guard-pipe \
    --require-receipt-timer --require-request-release-samples --require-owner-decision-read --require-owner-admission-helper \
    --require-both-receipt-wait --require-sidecar-slot --single-role cover "$bundle/cover"
```
