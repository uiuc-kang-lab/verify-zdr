# Refused cover with the sealed one-byte admission helper

The enrolled helper read the 65-byte private record and EOF, wrote one decision byte, and exited successfully. The owner read that byte and EOF from its two-byte buffer. The signed epoch had readiness 0 and 0 answer bytes. [Helper trace](owner-encoder.json) · [Response buffer](helper-response.json) · [Signed result](cover.json) · [Capture provenance](cover-supervisor.json)

The owner query-to-send-return sample took 6,585,527 ns in this capture and 840,147,046 ns in the earlier full-encoder cover. Native read bounds below are elapsed nanoseconds in those individual captures. The enrolled client and EIF are the same. [Earlier capture](../../owner-decision-read-fixture/refused/cover.json)

| Duration | Earlier full encoder | One-byte helper |
| --- | ---: | ---: |
| Decision unavailable after read entry | [8,035,292, 840,741,311] | [0, 7,438,199] |
| Ready to completed read | [0, 3,059,866] | [0, 842,848,343] |
| Read entry to completion | [8,035,292, 843,704,814] | [0, 850,205,561] |

## Reproduce

Use the supervisor and replay revision `4c09a8617c7dc5a972c2c4f6389eeb41ac2bab84`. Supply the enrolled binaries and EIF. Launch used `--owner-admission-helper` with the helper digest in the provenance.

```sh
p=proof/v3-oblivious-inference
f="$p/owner-admission-helper-fixture/refused"
tar -xzf "$f/cover.tar.gz" -C "$bundle"
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" "$bin/nitro-client" "$bin/mailbox-encode" \
    --candidate-profile allocation-free-withheld-recipient-v1 --fixture-case refused65 \
    --private-record "$f/refused65.record" --reference-binary "$bin/v3-verified-recipient" --addressed-exit-helper "$helper" \
    --require-private-notification --require-closed-source --require-prearmed-output --require-guard-pipe \
    --require-receipt-timer --require-request-release-samples --require-owner-decision-read --require-owner-admission-helper --single-role cover "$bundle/cover"
python3 -B "$p/check_owner_encoder_trace.py" "$bundle/cover"
```
