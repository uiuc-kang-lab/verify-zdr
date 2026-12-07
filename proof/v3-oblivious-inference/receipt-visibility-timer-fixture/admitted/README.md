# Admitted checkpoints with one receipt visibility wait

Two non-debug Nitro epochs used client `9e7ad3b8444071c2f5feb73322087ebe5fd9a678851c94e0aa1962330ec7fead`, guest image `c448bb8b43a32313708fd624cd3ae081e870061ea61736aa430e00cc62aa53e3`, and a 210-second cutoff. Both returned readiness 1, the three addressed bytes `2 +`, and EOF. The cover owner used its 65-byte private file and produced one authenticated 1,052-byte request. Both source stages waited for decoder-pipe closure, read with demands of 1,025 bytes and one byte, then issued a single 3-byte write from the original data buffer. The replay followed the pipe ends and the duplicate write descriptor through the recipient reads and EOF. [Signed paired replay](pair.json) · [Genuine provenance](genuine-supervisor.json) · [Cover provenance](cover-supervisor.json) · [Owner handoff](owner-encoder.json)

The supervisor arms a monotonic timerfd from the observed receipt time plus its public visibility delay. The stage waits for visibility using that descriptor and a cancellation descriptor in one indefinite poll. The strict replay binds the arm and the successful poll to the same timer and checks their order before the stage write. [Timer replay](../../check_public_deadlines.py)

## Recipient timing

Times are milliseconds after each role received its own checkpoint notification. The intervals identify stops at which the observed syscall brackets force the two roles to differ. The previous pair used the same client and an earlier supervisor. Each row represents one genuine and one cover epoch. [Previous pair](../../allocation-free-withheld-fixture/admitted/pair.json)

| Supervisor | Different returned byte counts (ms) | Different read widths or EOF (ms) | Minimum worst error after one constant shift (ms) |
| --- | --- | --- | ---: |
| Previous | [400.189715, 401.506131) | [400.189715, 401.506131), [899.855135, 899.887918) | 0.577999 |
| Receipt timer | [401.094491, 401.610902) | [401.094491, 401.610902), [900.643401, 901.298869) | 0.034085 |

| Receipt-timer role | Positive read brackets (ms) | EOF read bracket (ms) |
| --- | --- | --- |
| Genuine | [400.679960, 401.542413], [401.610902, 401.650314] | [901.298869, 901.366915] |
| Cover | [400.717461, 401.007278], [401.063015, 401.094491] | [900.568024, 900.643401] |

The stage checked its visibility gate 399.959172 ms after receipt in genuine and 399.978539 ms in cover. That interval differed by 19.367 microseconds. Cover finished the three-byte answer and EOF earlier in the corresponding separated brackets. A best-fit constant offset still leaves at least 34.085 microseconds of error across these three recipient returns.

The hardware sessions provide one observation per role. They do not estimate the frequency of the observed timing differences.

## Reproduce

Unpack both archives into one directory and use the enrolled EIF and binaries. The genuine and cover provenance records identify the capture and replay revisions.

```sh
p=proof/v3-oblivious-inference
f="$p/receipt-visibility-timer-fixture/admitted"
for role in genuine cover; do tar -xzf "$f/$role.tar.gz" -C "$bundle"; done
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" \
    "$bin/nitro-client" "$bin/mailbox-encode" "$bundle/genuine" "$bundle/cover" \
    --candidate-profile allocation-free-withheld-recipient-v1 --fixture-case boundary64 \
    --require-private-notification --require-closed-source --require-prearmed-output --require-guard-pipe --require-receipt-timer \
    --private-record "$f/boundary64.record" --reference-binary "$bin/v3-verified-recipient" \
    --addressed-exit-helper "$helper"
```
