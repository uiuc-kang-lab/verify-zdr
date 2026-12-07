# Admitted cover with an observed private decision read

This non-debug Nitro cover used the allocation-free client and supervisor `62ac49ad8c98a329ad703c9fa718d1cbb4db0f02`. The owner received the prompt query, request cue, and cutoff ticket over its enrolled socket. Its two successful one-byte sends both used address `0x7fdaf1cf4e50` on socket 8 in owner thread 16. The strict raw replay checked their order and source address. The prompt decision, ticket reply, and authenticated readiness were 1. The addressed output contained 3 bytes (`2 +`). [Raw reply summary](owner-replies.json) · [Signed replay](cover.json) · [Capture provenance](cover-supervisor.json)

Preparation completed before the cutoff and before the ticket sample in this capture. The owner requested 1,053 bytes on response pipe 24 at address `0x7fdacc003090` and received 1,052 bytes. Its final one-byte read at `0x7fdacc0034ac` returned zero, exactly 1,052 bytes past the start of the same buffer. The payload was classified in place. Replay checked the fixed-width file and the sealed encoder’s input, output and exit. [Response read evidence](encoder-response.json)

The enrolled owner freezes the private record and ticket under the same lock. The kernel trace records the subsequent sends. The Python assignment itself has no syscall event. The raw address comparison is within this epoch. [Snapshot implementation](../../addressed_reference.py) · [Owner encoder](owner-encoder.json)

The client issued its same-fd one-byte admission read before the native release sleep. The raw observer checked the first read prefix and completed read by descriptor, address and line. The following elapsed-time bounds describe this epoch and include polling and relay uncertainty. [Signed timing report](cover.json)
 
| Quantity | Closed bound (ns) |
| --- | ---: |
| Decision unavailable after read entry | [4,276,065, 840,861,657] |
| Ready to completed read | [0, 1,345,611] |
| Read entry to completion | [4,276,065, 842,097,752] |
| Decision availability past release target | [0, 0] |
| Remaining preparation past release target | [0, 0] |

## Reproduce

Unpack the cover archive, supply the enrolled EIF and binaries, and use the replay revision in the capture provenance.

```sh
p=proof/v3-oblivious-inference
f="$p/owner-decision-read-fixture/admitted"
tar -xzf "$f/cover.tar.gz" -C "$bundle"
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" \
    "$bin/nitro-client" "$bin/mailbox-encode" --single-role cover "$bundle/cover" \
    --candidate-profile allocation-free-withheld-recipient-v1 --fixture-case boundary64 \
    --require-private-notification --require-closed-source --require-prearmed-output --require-guard-pipe \
    --require-receipt-timer --require-request-release-samples --require-owner-decision-read --private-record "$f/boundary64.record" \
    --reference-binary "$bin/v3-verified-recipient" --addressed-exit-helper "$helper"
```
