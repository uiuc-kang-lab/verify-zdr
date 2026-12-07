# Admitted output with prearmed timerfds

A genuine and a cover epoch ran on non-debug Nitro with the same enrolled client and guest image, the 64-byte prompt fixture, a 210-second cutoff, and supervisor `15946e0af3e9dba20b0a0cf32f77b7db1e3a12a6`. Each returned readiness 1, the three-byte answer `2 +`, and EOF. The cover owner consumed the length and 64 prompt bytes from the fixed-width file. Its sealed encoder produced a 1,052-byte request. The enrolled addressed decoder consumed the 16-byte record and emitted those same three bytes. [Genuine provenance](genuine-supervisor.json) · [Cover provenance](cover-supervisor.json) · [Encoder trace](owner-encoder.json) · [Decoder trace](sidecar.json)

Both staging threads observed decoder-pipe closure. The 1,025-byte data read returned three and the separate one-byte probe returned zero. Each thread then issued one successful three-byte write from its original read buffer and closed the output descriptor. The strict replay additionally checks the absolute monotonic timerfd set before each worker is created, the worker poll, and the corresponding publication write or retirement close. [Signed pair replay](pair.json)

## Timing against the previous admitted pair

Both pairs used the same client, guest, admitted input and role-specific fixture source. The earlier supervisor used relative waits for staged publication and writer retirement. The table shows the intervals where all return times consistent with the recorded syscall brackets give different observations between the two roles. Times are milliseconds after each role received its checkpoint notification. [Previous admitted pair](../closed-source-admitted-fixture/pair.json)

| Supervisor | Different byte counts (ms) | Different read widths or EOF (ms) | Minimum worst error after one time shift (ms) |
| --- | --- | --- | ---: |
| Relative waits | [400.608290, 401.319028) | [400.608290, 401.319028), [900.567029, 901.156421) | 0.007991 |
| Prearmed timerfds | [399.101058, 399.794200), [400.211962, 400.271537) | [399.101058, 399.794200), [400.211962, 400.271537), [899.596318, 900.186032) | 0.000000 |

In the prearmed pair, the genuine reader was ahead during each listed interval. In the preceding pair, the cover reader was ahead. A constant genuine-minus-cover offset between −694.187 and −693.142 microseconds is consistent with all three prearmed return brackets. The preceding pair still required 7.991 microseconds of error after fitting its best offset.

The write and retirement times below are measured from each observed receipt. Timer targets are relative to the public cutoff. The kernel controls when the awakened thread next runs and when the reader returns.

| Capture | Publication target (ms) | Write begins (ms) | Write returns (ms) | Retirement target (ms) | Guard close begins (ms) | Guard close returns (ms) |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Relative genuine | 398.795054 | 399.231705 | 399.903979 | 898.795054 | 899.303032 | 899.985457 |
| Relative cover | 398.712015 | 399.136688 | 399.744826 | 898.712015 | 899.150004 | 899.757604 |
| Timerfd genuine | 398.600843 | 398.874408 | 398.922073 | 898.600843 | 898.937681 | 898.989854 |
| Timerfd cover | 398.799803 | 399.319479 | 399.912253 | 898.799803 | 899.285250 | 899.874650 |

Each supervisor contributed one epoch per role. These intervals characterize the recorded executions. Estimating the role-conditioned timing distributions would require repeated trials.

## Reproduce

The replay revision is `9874df03d8b573a8ab48723055612e40ce0f77c9`. Unpack each archive into the same directory and supply the enrolled EIF and binaries.

```sh
p=proof/v3-oblivious-inference
f="$p/absolute-timerfd-admitted-fixture"
for role in genuine cover; do tar -xzf "$f/$role.tar.gz" -C "$bundle"; done
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" \
    "$bin/nitro-client" "$bin/mailbox-encode" "$bundle/genuine" "$bundle/cover" \
    --candidate-profile uniform-decode-recipient-v1 --fixture-case boundary64 \
    --require-private-notification --require-closed-source --require-prearmed-output \
    --private-record "$f/boundary64.record" --reference-binary "$bin/v3-verified-recipient" \
    --addressed-exit-helper "$helper"
```
