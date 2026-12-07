# Refused checkpoints on the allocation-free withheld client

Two non-debug Nitro epochs used client `9e7ad3b8444071c2f5feb73322087ebe5fd9a678851c94e0aa1962330ec7fead`, guest image `c448bb8b43a32313708fd624cd3ae081e870061ea61736aa430e00cc62aa53e3`, and a 210-second cutoff. Both returned readiness 0, zero addressed bytes, and EOF. The cover owner used its 65-byte private file and produced one authenticated 1,052-byte request. Both source stages waited for decoder-pipe closure, read with demands of 1,025 bytes and one byte, then issued a single 0-byte write from the original data buffer. The replay followed the pipe ends and the duplicate write descriptor through the recipient reads and EOF. [Signed paired replay](pair.json) · [Genuine provenance](genuine-supervisor.json) · [Cover provenance](cover-supervisor.json) · [Owner handoff](owner-encoder.json)

The paired hardware capture checks the enrolled client's observable behavior for this fixture. The compiled client checker separately verifies that creating and dropping the withheld result bypasses allocation and deallocation. [Native checker](../../check_allocation_free_withheld.py)

## Recipient timing

Times are milliseconds after each role received its own checkpoint notification. The intervals identify stops at which the observed syscall brackets force the two roles to differ. The previous pair used an earlier client and supervisor. Each row represents one genuine and one cover epoch. [Previous pair](../../guard-pipe-refused-fixture/pair.json)

| Client | Different returned byte counts (ms) | Different read widths or EOF (ms) | Minimum worst error after one constant shift (ms) |
| --- | --- | --- | ---: |
| Previous | none | [899.208529, 899.811505) | 0.000000 |
| Allocation-free withheld | none | [901.216681, 901.539621) | 0.000000 |

The hardware sessions provide one observation per role. They do not estimate the frequency of the observed timing differences.

## Reproduce

Unpack both archives into one directory and use the enrolled EIF and binaries. The genuine and cover provenance records identify the capture and replay revisions.

```sh
p=proof/v3-oblivious-inference
f="$p/allocation-free-withheld-fixture/refused"
for role in genuine cover; do tar -xzf "$f/$role.tar.gz" -C "$bundle"; done
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" \
    "$bin/nitro-client" "$bin/mailbox-encode" "$bundle/genuine" "$bundle/cover" \
    --candidate-profile allocation-free-withheld-recipient-v1 --fixture-case refused65 \
    --require-private-notification --require-closed-source --require-prearmed-output --require-guard-pipe \
    --private-record "$f/refused65.record" --reference-binary "$bin/v3-verified-recipient" \
    --addressed-exit-helper "$helper"
```
