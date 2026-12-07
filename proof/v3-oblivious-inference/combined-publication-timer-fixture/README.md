# One receipt and publication timer on an admitted genuine/cover pair

Both signed Nitro epochs delivered `2 +` and EOF. After the two reads from the closed staged source, each output thread made one poll on the shared receipt/publication timer before its single output write. Its absolute target was the later of the public publication time and authenticated receipt visibility. The cover also consumed one 16-byte addressed decoder slot. [Signed pair](pair.json) · [Raw timer reconstruction](combined-timers.json) · [Genuine provenance](genuine-supervisor.json) · [Cover provenance](cover-supervisor.json)

The following values are nanoseconds. Eligibility requires the public target, visible receipt and buffered source. These samples describe this pair.

| Role | Eligibility past public target | Gate check past eligibility | Check to write start | Write call |
| --- | ---: | ---: | ---: | ---: |
| Genuine | 0 | 484,746 | 13,311 | 559,766 |
| Cover | 0 | 524,759 | 14,058 | 603,458 |

## Reproduce

Unpack each role archive into the same directory, supply the enrolled binaries and EIF, and run the verifier from the revision in the capture provenance.

```sh
p=proof/v3-oblivious-inference
f="$p/combined-publication-timer-fixture"
for role in genuine cover; do tar -xzf "$f/$role.tar.gz" -C "$bundle"; done
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" "$bin/nitro-client" "$bin/mailbox-encode" \
    --require-private-notification --require-closed-source --require-prearmed-output --require-guard-pipe \
    --require-receipt-timer --require-request-release-samples --require-owner-decision-read --require-owner-admission-helper \
    --require-sidecar-slot --require-both-receipt-wait --require-combined-publication-timer \
    --candidate-profile allocation-free-withheld-recipient-v1 --fixture-case boundary64 \
    --private-record "$f/boundary64.record" --reference-binary "$bin/v3-verified-recipient" \
    --addressed-exit-helper "$helper" "$bundle/genuine" "$bundle/cover"
```

Replay revision `73346308` with the same arguments and `--compare-pipe-windows` to reproduce the two clock comparisons. Both captures permit a publication at 500,538,817 ns and final close at 1,000,478,350 ns after the public cutoff. At equal times after the authenticated receipt, the publication brackets are separated by 38,900 ns. A count before the first read must differ throughout that interval on these two recorded schedules. [Kernel probe windows](clock-windows.json)
