# Admitted cover with the sealed one-byte admission helper

The enrolled helper read the 65-byte private record and EOF, wrote one decision byte, and exited successfully. The owner read that byte and EOF from its two-byte buffer. The signed epoch had readiness 1 and 3 answer bytes. [Helper trace](owner-encoder.json) · [Response buffer](helper-response.json) · [Signed result](cover.json) · [Capture provenance](cover-supervisor.json)

The owner query-to-send-return sample took 6,775,164 ns in this capture and 839,790,963 ns in the earlier full-encoder cover. Native read bounds below are elapsed nanoseconds in those individual captures. The enrolled client and EIF are the same. [Earlier capture](../../owner-decision-read-fixture/admitted/cover.json)

| Duration | Earlier full encoder | One-byte helper |
| --- | ---: | ---: |
| Decision unavailable after read entry | [4,276,065, 840,861,657] | [0, 7,652,456] |
| Ready to completed read | [0, 1,345,611] | [0, 830,850,902] |
| Read entry to completion | [4,276,065, 842,097,752] | [0, 838,420,076] |

## Reproduce

Use the supervisor and replay revision `4c09a8617c7dc5a972c2c4f6389eeb41ac2bab84`. Supply the enrolled binaries and EIF. Launch used `--owner-admission-helper` with the helper digest in the provenance.

```sh
p=proof/v3-oblivious-inference
f="$p/owner-admission-helper-fixture/admitted"
tar -xzf "$f/cover.tar.gz" -C "$bundle"
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" "$bin/nitro-client" "$bin/mailbox-encode" \
    --candidate-profile allocation-free-withheld-recipient-v1 --fixture-case boundary64 \
    --private-record "$f/boundary64.record" --reference-binary "$bin/v3-verified-recipient" --addressed-exit-helper "$helper" \
    --require-private-notification --require-closed-source --require-prearmed-output --require-guard-pipe \
    --require-receipt-timer --require-request-release-samples --require-owner-decision-read --require-owner-admission-helper --single-role cover "$bundle/cover"
python3 -B "$p/check_owner_encoder_trace.py" "$bundle/cover"
```
