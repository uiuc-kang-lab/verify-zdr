# Refused output with a traced duplicate pipe guard

Two independently signed, non-debug Nitro epochs used the same enrolled client and guest image, a 210-second cutoff, and supervisor `fb1ff8f60bb2c0e95137217e01e86f6945cb051a`. Both returned readiness 0, zero answer bytes, and EOF. In the cover epoch the owner read the fixed 65-byte record, which holds a refusal length byte of 65 and 64 ASCII `x` bytes. It produced a 1,052-byte authenticated request. The completed dummy decoder consumed the 16-byte refusal record, wrote zero bytes, and exited with status 65. [Signed pair](pair.json) · [Genuine provenance](genuine-supervisor.json) · [Cover provenance](cover-supervisor.json) · [Owner encoder](owner-encoder.json)

Each stage observed decoder-pipe closure, read with demands of 1,025 and one byte, and received zero both times. It made one zero-byte write from the data buffer and closed its output. Each supervisor traced creation of the output pipe with `pipe2` and duplication of its write end with `F_DUPFD_CLOEXEC`. The retirement worker waited for its separately prearmed absolute timerfd and then closed that same duplicate. The strict replay also binds the recipient’s EOF read demand and zero return to the read end of that same pipe.

## Receipt-relative EOF

The table shows the interval in which one reader had certainly returned EOF and the other had yet to enter its EOF read. Each time is measured from that role's observed receipt. The earlier pair used relative waits. [Previous closed-source refusals](../closed-source-refused-fixture/pair.json)

| Pair | Earlier EOF | Certain separation interval (ms) | Possible separation interval (ms) |
| --- | --- | --- | --- |
| Relative waits | Genuine | [899.464686, 899.615834) | [899.414324, 899.686074) |
| Prearmed, traced guard | Genuine | [899.208529, 899.811505) | [899.159076, 899.862414) |

Intervals below are milliseconds after each observed receipt. The guard target is fixed from cutoff. Closing the guard and observing EOF also require host scheduling.

| Capture | Guard target | Guard close begins | Guard close returns | EOF read begins | EOF read returns |
| --- | ---: | ---: | ---: | ---: | ---: |
| Relative genuine | 898.752377 | 899.194267 | 899.290918 | 899.414324 | 899.464686 |
| Relative cover | 898.847756 | 899.096821 | 899.207088 | 899.615834 | 899.686074 |
| Prearmed genuine | 898.618675 | 898.930941 | 898.986865 | 899.159076 | 899.208529 |
| Prearmed cover | 899.039091 | 899.516564 | 899.682468 | 899.811505 | 899.862414 |

The new guard targets were 420.416 microseconds apart after their respective receipts. The EOF brackets were 602.976–703.338 microseconds apart. Subtracting the target displacement leaves 182.560–282.922 microseconds between the two target-to-EOF delays.

There is one epoch per role in each pair. The timing brackets describe those four epochs.

## Reproduce

Unpack each capture in the same directory. Use the enrolled EIF and binaries with paired replay revision `f4e90870c4d91126389fcc84af84b047ca61e701`.

```sh
p=proof/v3-oblivious-inference
f="$p/guard-pipe-refused-fixture"
for role in genuine cover; do tar -xzf "$f/$role.tar.gz" -C "$bundle"; done
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" \
    "$bin/nitro-client" "$bin/mailbox-encode" "$bundle/genuine" "$bundle/cover" \
    --candidate-profile uniform-decode-recipient-v1 --fixture-case refused65 \
    --require-private-notification --require-closed-source --require-prearmed-output --require-guard-pipe \
    --private-record "$f/refused65.record" --reference-binary "$bin/v3-verified-recipient" \
    --addressed-exit-helper "$helper"
```
