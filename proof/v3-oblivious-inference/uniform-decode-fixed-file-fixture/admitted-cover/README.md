# Admitted fixed-file cover on the shared sidecar handoff

The input file has one length byte (`0x40`) followed by `What is 2 + 2?` padded with ASCII spaces to 64 bytes. One non-debug Nitro cover epoch used the uniform-decode client and the trusted supervisor at revision `24bfa2e80c8b41d45ca65367fda38f9446f98887`. The supervisor source and file are bound to this archive in the host provenance. [Input file](boundary64.record) · [Provenance](cover-supervisor.json)

The fixed-file replay checks the file's 65-byte read and EOF, then the owner encoder's 65-byte input and 1,052-byte output. Readiness 1 authorized the frozen 16-byte answer record. The common sidecar handoff took that record after notification and client success. The separate decoder consumed 16 bytes, returned the three bytes `2 +`, and exited 0. The independent replay recomputes the answer with both enrolled executables. [Signed replay](cover.json) · [Owner transfers](owner-encoder.json) · [Decoder transfers](sidecar.json)

Run the following commands with the enrolled EIF, verifier, client, owner reference and addressed decoder available. The standalone trace checker identifies the unique enrolled-supervisor record write, the child's fixed-width stdin return, its stdout return and its exit. The frozen supervisor establishes the pipe connection.

```sh
p=proof/v3-oblivious-inference
f="$p/uniform-decode-fixed-file-fixture/admitted-cover"
tar -xzf "$f/cover.tar.gz" -C "$bundle"
python3 -B "$p/canonical_candidate_replay.py" "$image" "$verifier" \
    "$bin/nitro-client" "$bin/mailbox-encode" "$bundle/cover" \
    --single-role cover --candidate-profile uniform-decode-recipient-v1 \
    --fixture-case boundary64 --private-record "$f/boundary64.record" \
    --require-private-notification --reference-binary "$bin/v3-verified-recipient" \
    --addressed-exit-helper "$helper"
python3 -B "$p/check_admitted_sidecar_trace.py" "$bundle/cover"
```
