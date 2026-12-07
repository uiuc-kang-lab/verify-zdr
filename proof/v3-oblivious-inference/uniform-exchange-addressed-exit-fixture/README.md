# Admitted cover with the direct-write decoder

This non-debug Nitro epoch used the 64-byte admitted fixture and the `uniform-exchange-recipient-v1` client. The sealed reference prepared the private record, and the separately enrolled decoder wrote the three bytes `2 +` to the addressed reader. Readiness was 1. The decoder SHA-256 was `e7e2cd545b693ecd846904ce9943b0f4fe9c1a682d0d64561775786dd581962a`. [Replay](replay.json)

Unpack `cover.tar.gz` and run `canonical_candidate_replay.py` with the enrolled EIF, verifier, client, encoder and the unpacked `cover` directory. Select `--single-role cover --candidate-profile uniform-exchange-recipient-v1 --fixture-case boundary64 --require-private-notification --reference-binary "$bin/v3-verified-recipient" --addressed-exit-helper "$helper"`. Replay verifies the signed epoch and compares the addressed result with both executables. [Decoder build and proof](../addressed-exit-controls/README.md)
