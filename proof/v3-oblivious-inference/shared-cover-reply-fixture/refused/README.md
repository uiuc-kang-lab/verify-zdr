# Refused cover owner replies

This non-debug Nitro cover used the allocation-free client and supervisor `1150d24346402e99b4866a0ee1ba690cd7a91bef`. The owner received the prompt query, request cue, and cutoff ticket over its enrolled socket. Its two successful one-byte sends both used address `0x7faa52a94e50` on socket 7 in owner thread 17. The strict raw replay checked their order and source address. The prompt decision, ticket reply, and authenticated readiness were 0. The addressed output contained 0 bytes. [Raw reply summary](owner-replies.json) · [Signed replay](cover.json) · [Capture provenance](cover-supervisor.json)

Preparation completed before the cutoff and before the ticket sample in this capture. The enrolled owner freezes the private record and ticket under the same lock. The kernel trace records the subsequent sends. The Python assignment itself has no syscall event. The raw address comparison is within this epoch. [Snapshot implementation](../../addressed_reference.py) · [Owner encoder](owner-encoder.json)

## Reproduce

Unpack the cover archive, supply the enrolled EIF and binaries, and use the replay revision in the capture provenance.

```sh
p=proof/v3-oblivious-inference
f="$p/shared-cover-reply-fixture/refused"
tar -xzf "$f/cover.tar.gz" -C "$bundle"
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" \
    "$bin/nitro-client" "$bin/mailbox-encode" --single-role cover "$bundle/cover" \
    --candidate-profile allocation-free-withheld-recipient-v1 --fixture-case refused65 \
    --require-private-notification --require-closed-source --require-prearmed-output --require-guard-pipe \
    --require-receipt-timer --private-record "$f/refused65.record" \
    --reference-binary "$bin/v3-verified-recipient" --addressed-exit-helper "$helper"
```
