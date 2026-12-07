# Fixed-frame recipient captures

The refused pair uses the same two-role client, service image and sealed receipt gate in two independently launched non-debug Nitro epochs. Both decoders read a complete 17-byte frame, wrote zero bytes and exited 65. From native gate entry through exit each executed 46,107,129 user instructions on the checked complete-transfer path. The genuine sender wrote one private frame and exited 0. The cover sender wrote a 29-byte diagnostic to stderr and exited 1. The recipient observed zero answer bytes in both runs. The minimum possible maximum difference between the physical close times across the two clock origins was 484,789 ns. [Paired replay](refused/pair.json) · [Genuine replay](refused/genuine.json) · [Provenance](refused/provenance.json)

Reproduce using the common-refusal build's `nitro-framed-client` and its adjacent `mailbox-encode` and `v3-addressed-gate`. Extract the two archives under the same directory. Run the command from the repository root with the enrolled image, offer verifier and binaries.

```sh
p=proof/v3-oblivious-inference
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" "$bin/nitro-framed-client" "$bin/mailbox-encode" \
    --candidate-profile framed-recipient-v1 --fixture-case refused65 \
    --private-record "$p/framed-recipient-fixture/refused/private.record" --reference-binary "$bin/v3-verified-recipient" \
    --require-private-notification --require-closed-source --require-prearmed-output --require-guard-pipe \
    --require-receipt-timer --require-request-release-samples --require-both-receipt-wait --require-combined-publication-timer \
    --require-owner-decision-read --require-owner-admission-helper --require-sidecar-slot --require-common-sidecar-report \
    --require-presealed-sidecar --require-prelaunched-sidecar --require-sidecar-writer-cost --compare-pipe-windows \
    "$captures/genuine" "$captures/cover"
```

In the admitted pair both roles delivered the three bytes `2 +` to the recipient. Both gates executed 46,107,129 user instructions with a complete write. The physical publication and final-close times were jointly compatible with a minimum maximum difference of 361,640 ns across the cutoff and receipt clock origins. To replay, use the admitted archives, their private record and `--fixture-case boundary64`. [Paired replay](admitted/pair.json) · [Raw capture provenance](admitted/provenance.json)

The joined refusal pair uses `framed-recipient-v2` from the `--joined-framed-recipient` build. Replay the joined archives with their adjacent release binaries, `--candidate-profile framed-recipient-v2` and `--fixture-case refused65`. Both enrolled senders exited zero without a diagnostic on stderr. Both gates exited 65, delivered zero bytes and executed 46,107,129 user instructions. The genuine stage recorded its successful sender confirmation 587 ns before its zero-byte write began. The smallest jointly feasible maximum close-time difference was 487,077 ns. The captures exercised ordinary completion. Guard retention during cancellation is checked separately. [Joined replay](joined-refused/pair.json) · [Provenance](joined-refused/provenance.json)

In the joined admitted pair, the genuine stage confirmed sender exit 915 ns before beginning its three-byte write. Both recipients received `2 +`, both senders exited zero, and both gates completed the same 46,107,129-instruction path. The minimum maximum effect difference across the two clock origins was 360,980 ns for this pair. Use the joined admitted archives and `--fixture-case boundary64`. [Joined admitted replay](joined-admitted/pair.json) · [Provenance](joined-admitted/provenance.json)

The postfork admitted pair uses `framed-recipient-v3` and the same client ELF as v2. Both enrolled senders and decoders forked before either public writer existed. Both recipients received `2 +`. The two late cover helper exits preceded guard close by at least 62.139 seconds. The final-close delay after guard release lies between zero and 1,803,649 ns in the genuine run and between zero and 705,374 ns in cover. The minimum maximum difference in publication and final close across the two clock origins was 194,422 ns. These intervals bound these particular executions. [Postfork admitted replay](postfork-admitted/pair.json) · [Provenance](postfork-admitted/provenance.json)

Both senders in the postfork refused pair exited zero and delivered no bytes. The cover's two late helpers had exited at least 61.856 seconds before guard close. The smallest jointly feasible maximum close-time difference was 8,031 ns across the receipt and cutoff origins. The single-pair observation supplies no population or adaptive-stopping bound. [Postfork refused replay](postfork-refused/pair.json) · [Provenance](postfork-refused/provenance.json)

The direct admitted pair uses the client built with `--direct-framed-recipient` and replay profile `framed-recipient-v4`. Both recipients received `2 +`. The genuine private frame writer transferred all 17 bytes in its first syscall, taking seven user instructions through its return. Both complete decoder gates took 46,107,129 user instructions. The smallest jointly feasible maximum difference in publication and final close across the cutoff and receipt origins was 213,303 ns in this pair. [Direct admitted replay](direct-admitted/pair.json) · [Provenance](direct-admitted/provenance.json)

The direct refused pair used the independently rebuilt v4 client and `--fixture-case refused65`. Both senders exited zero, both receipts carried zero, and neither recipient received answer bytes. The genuine sender transferred the complete 17-byte withholding frame in 7 user instructions. Both gates took 46,107,129 user instructions. The smallest jointly feasible maximum close-time difference across the two origins was 23,192 ns for these executions. [Direct refused replay](direct-refused/pair.json) · [Provenance](direct-refused/provenance.json)

### Count-balanced direct recipient

The enrolled v5 cover ran the fixed 65-byte arithmetic record against the non-debug service. Its private recipient accepted a complete 17-byte frame, wrote the three bytes `2 +`, and exited zero. The replay counted 46,107,135 gate instructions. A separate signed v5 genuine epoch produced the same bytes and gate count. These captures used different epochs on one physical host. [Cover handoff](balanced-admitted-cover/handoff.json) · [Cover client observation](balanced-admitted-cover/client.json) · [Genuine signed join](standalone-loopback-v5/join.json)

Unpack `balanced-admitted-cover/cover.tar.gz` and use the following arguments for strict single-role replay. Set `fixture` to the archived fixture directory, `run` to the unpacked directory, and the remaining paths to the enrolled binaries.

```bash
python3 -B proof/v3-oblivious-inference/canonical_candidate_replay.py \
    "$image" "$verifier" "$bin/nitro-framed-client" "$bin/mailbox-encode" \
    --candidate-profile framed-recipient-v5 --single-role cover --fixture-case boundary64 \
    --addressed-exit-helper "$gate" --reference-binary "$bin/v3-verified-recipient" \
    --private-record "$fixture/private.record" --require-private-notification \
    --require-closed-source --require-prearmed-output --require-guard-pipe \
    --require-receipt-timer --require-request-release-samples --require-both-receipt-wait \
    --require-combined-publication-timer --require-owner-admission-helper \
    --require-owner-decision-read --require-sidecar-writer-cost --require-presealed-sidecar \
    --require-prelaunched-sidecar --require-common-sidecar-report --require-sidecar-slot "$run/cover"
```
