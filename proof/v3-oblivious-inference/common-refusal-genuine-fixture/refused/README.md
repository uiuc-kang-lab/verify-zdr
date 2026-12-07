# Refused genuine epoch on the common-refusal release

The client opened no stdout duplicate, wrote 29 diagnostic bytes to stderr and exited 1. The recipient received zero answer bytes. [Native checker output](native-cost.txt) records the compiler-path counts. The non-debug Nitro offer bound the existing service image; the trusted supervisor enrolled release client `f90d59415dbf708b414327be4fc9525518c43737c7fae92719c725267bfd3c97`. Strict replay checked readiness 0, the receiver’s wait on the genuine sender, and the single combined publication timer. [Signed result](genuine.json) · [Post-checkpoint I/O](postcut.json) · [Capture provenance](genuine-supervisor.json)

## Reproduce

Capture used `c6e23dc10aaadace787b14f33a2fc1d146a245b6`. Use independent replay revision `b8406a9692ff6e8a454886c45852f0778aef7256` with the enrolled EIF, verifier, new client and encoder. This replay revision emits the native count on its first stdout line, followed by the JSON result. The archive preserves both.

```sh
p=proof/v3-oblivious-inference
f="$p/common-refusal-genuine-fixture/refused"
tar -xzf "$f/genuine.tar.gz" -C "$bundle"
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" "$bin/nitro-client" "$bin/mailbox-encode" \
    --candidate-profile common-refusal-recipient-v1 --fixture-case refused65 \
    --require-private-notification --require-closed-source --require-prearmed-output --require-guard-pipe \
    --require-receipt-timer --require-request-release-samples --require-both-receipt-wait \
    --require-combined-publication-timer --require-genuine-writer-cost --single-role genuine "$bundle/genuine"
```
