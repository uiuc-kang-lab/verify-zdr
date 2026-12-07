# Matched genuine and cover epochs on the common-refusal client

Each pair reuses the archived genuine epoch and adds an independently launched cover epoch. Both roles used the same client, service image, public launch configuration and 210-second cutoff. The admission helper received the cover's private 65-byte record. Replay checked the signed service offers, enrollment, distinct challenges, owner decision, sender exit, receipt gate, guarded pipe and each writer's native cost.

The guest signs its service offer. Host clock samples and local process traces come from the trusted capture supervisor. The paired reports compare feasible pipe effects with two clock origins. A common schedule is a choice of publication and close times consistent with both observed brackets. A disjoint interval describes these particular runs.

| Case | Addressed bytes in each role | Feasible common effects from receipt | Feasible common effects from public cutoff |
| --- | --- | --- | --- |
| Refused | 0 | Final close at 899,215,073 ns | Final close at 1,000,597,066 ns |
| Admitted | 3 (`2 +`) | Publication at 399,362,892 ns and final close at 899,400,107 ns | Disjoint publication brackets |

The admitted cover's publication upper bound is 500,440,906 ns after cutoff. The genuine lower bound is 500,488,990 ns. At any offset in that 48,084 ns interval, an undrained pipe has incompatible modeled responses across the two captures for polling, counting queued bytes or reading one byte. Both refused pipes remain empty. Their close brackets overlap under each origin. These conclusions apply to the observed epochs and the pipe model. [Admitted pair](admitted/pair.json) · [Refused pair](refused/pair.json)

## Reproduce

Use capture revision `c6e23dc10aaadace787b14f33a2fc1d146a245b6` and replay revision `ff769a5370a4269232352581171f605c1aeb30f1`. Supply the pinned EIF, verifier, client tools and addressed helper. Each case includes its record and archive hashes.

```sh
p=proof/v3-oblivious-inference
for label in refused admitted; do
    folder="$p/common-refusal-pair-fixture/$label"
    bundle=$(mktemp -d)
    tar -xzf "$p/common-refusal-genuine-fixture/$label/genuine.tar.gz" -C "$bundle"
    tar -xzf "$folder/cover.tar.gz" -C "$bundle"
    case "$label" in refused) fixture=refused65 ;; admitted) fixture=boundary64 ;; esac
    python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" "$bin/nitro-client" "$bin/mailbox-encode" \
        --candidate-profile common-refusal-recipient-v1 --fixture-case "$fixture" \
        --private-record "$folder/private.record" --reference-binary "$bin/v3-verified-recipient" --addressed-exit-helper "$helper" \
        --require-private-notification --require-closed-source --require-prearmed-output --require-guard-pipe \
        --require-receipt-timer --require-request-release-samples --require-owner-decision-read --require-owner-admission-helper \
        --require-sidecar-slot --require-common-sidecar-report --require-combined-publication-timer --require-both-receipt-wait \
        --require-genuine-writer-cost --require-sidecar-writer-cost --compare-pipe-windows "$bundle/genuine" "$bundle/cover"
done
```

## Admitted cover with the decoder sealed before client launch

The additional cover epoch used supervisor and replay revision `7b9d6570` with the same client, private record, service and archived admitted genuine epoch. Repeat the admitted replay above with `folder="$p/common-refusal-pair-fixture/presealed-admitted"`, unpacking that cover archive, and add `--require-presealed-sidecar`.

The supervisor sealed fd 7 before its first worker thread. The decoder inherited fd 7, and the request thread issued no seal. From the request thread's wake sample to the supervisor's decoder-start sample, the first admitted cover took 11,182,594 ns and this cover took 4,555,645 ns. The two samples do not isolate the effect of moving executable setup.

This pair admits a common cutoff-relative publication at 500,502,621 ns and a common final close at 1,000,461,747 ns. Relative to receipt, the genuine publication upper bound is 399,671,221 ns and the cover lower bound is 399,733,980 ns. Thus a 62,759 ns disjoint interval remains with the new supervisor even though both recipients received the same bytes. [Paired replay](presealed-admitted/pair.json) · [Provenance](presealed-admitted/provenance.json)
