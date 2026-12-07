# Sampled native request sleep on an admitted Nitro pair

The genuine and cover clients each returned the three addressed bytes `2 +` and EOF. Both non-debug Nitro epochs used the allocation-free client with supervisor and replay revision `b41b8468263cbfe761c0a8aa1d31a69e26a0c1bf`. The strict signed replay checked the request sleep entry and return samples for both roles. [Paired replay](pair.json) · [Genuine provenance](genuine-supervisor.json) · [Cover provenance](cover-supervisor.json)

All values are nanoseconds. Entry and return samples are relative to the client’s absolute target. The remaining columns give closed elapsed-time bounds. The header endpoint is the relay’s sample after reading the first request header.

| Role | Entry sample | Return sample | Preparation past target | Eligible to sleep return | Sleep return to header sample |
| --- | ---: | ---: | ---: | ---: | ---: |
| Genuine | -163,748,032 | 5,444,550 | [0, 0] | [0, 1,817,271] | [0, 1,817,271] |
| Cover | -141,050,077 | 2,465,284 | [0, 0] | [0, 1,377,513] | [0, 1,377,513] |

The cover owner sampled its clock 142,972,342 ns before the request target, just before sending its admission decision. The client consumed that decision before it entered its native sleep. The last column includes relay and scheduling work. These bounds describe this pair. [Cover encoder](owner-encoder.json) · [Cover decoder](sidecar.json)

## Reproduce

Unpack each role archive into the same directory, supply the enrolled EIF and binaries, and run the verifier from the replay revision.

```sh
p=proof/v3-oblivious-inference
f="$p/request-release-samples-fixture"
for role in genuine cover; do tar -xzf "$f/$role.tar.gz" -C "$bundle"; done
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" "$bin/nitro-client" "$bin/mailbox-encode" \
    --require-private-notification --require-closed-source --require-prearmed-output --require-guard-pipe \
    --require-receipt-timer --require-request-release-samples --candidate-profile allocation-free-withheld-recipient-v1 \
    --fixture-case boundary64 --private-record "$f/boundary64.record" --reference-binary "$bin/v3-verified-recipient" \
    --addressed-exit-helper "$helper" "$bundle/genuine" "$bundle/cover"
```
