# Fixed recipient buffers on a confirmed refusal

Two non-debug Nitro epochs used the same allocation-free client, the 65-byte refused fixture, a 210-second cutoff and capture supervisor `e9416b8105f94ff345cd503b71f7ac52953552ea`. Both returned readiness zero and EOF without answer bytes. Both staging threads read zero twice from the closed decoder pipe, made one zero-byte write, and closed their output. [Signed pair](pair.json) · [Genuine provenance](genuine-supervisor.json) · [Cover provenance](cover-supervisor.json)

The cover owner's local ticket and reply were both zero. Its common gate confirmation checks the authenticated receipt against that authorization. The dummy decoder used the same receipt observation timestamp, consumed the 16-byte refusal record, emitted no bytes and exited with status 65. Replay checked its fd transfers and saw no published or taken private slot. The host code pins the in-memory gate assignment. [Cover gate evidence](cover-gate.json) · [Owner encoder](owner-encoder.json) · [Supervisor implementation](../addressed_reference.py)

## From final pipe close to EOF

Each bracket is in microseconds. The poll sample is taken after poll returns and before the read begins. The EOF-return bracket includes the read. The difference subtracts the cover duration from the genuine duration using both measured brackets. [Recomputed comparison](comparison.json) · [Earlier refused pair](../receipt-visibility-timer-fixture/refused/pair.json)

| Capture and event | Genuine (µs) | Cover (µs) | Genuine minus cover (µs) |
| --- | ---: | ---: | ---: |
| Earlier, EOF poll sample | [1,242.799, 1,825.117] | [479.344, 1,067.838] | [174.961, 1,345.773] |
| Earlier, EOF return | [1,242.799, 2,473.391] | [479.344, 1,123.798] | [119.001, 1,994.047] |
| Confirmed gate, EOF poll sample | [0.000, 675.738] | [126.656, 436.007] | [-436.007, 549.082] |
| Confirmed gate, EOF return | [0.000, 2,267.737] | [126.656, 497.354] | [-497.354, 2,141.081] |

In the earlier pair, genuine took at least 119.001 µs longer from final close to EOF return. In the new pair, the two durations could have been equal from final close to EOF return. These are single-epoch observations per role.

Measured from each authenticated receipt, the two EOF return brackets also overlapped. No receipt-relative stop forces a difference in this pair; the traces permit a difference over [899.316308, 900.908307) ms.

Both recipient reports recorded one `POLLHUP` and a zero-byte return. The genuine raw trace shows a signal-interrupted poll whose restart return was omitted. The cover raw trace shows a signal-interrupted poll whose restart return was omitted. 

## Reproduce

Unpack both archives into one directory, supply the enrolled EIF and binaries, and use the revision in each provenance record.

```sh
p=proof/v3-oblivious-inference
f="$p/confirmed-gate-refused-fixture"
for role in genuine cover; do tar -xzf "$f/$role.tar.gz" -C "$bundle"; done
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" "$bin/nitro-client" \
    "$bin/mailbox-encode" "$bundle/genuine" "$bundle/cover" --candidate-profile allocation-free-withheld-recipient-v1 \
    --fixture-case refused65 --require-private-notification --require-closed-source --require-prearmed-output \
    --require-guard-pipe --require-receipt-timer --private-record "$f/refused65.record" \
    --reference-binary "$bin/v3-verified-recipient" --addressed-exit-helper "$helper"
```
