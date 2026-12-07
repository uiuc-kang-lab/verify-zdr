# Admitted controls for the authenticated refusal exchange

The 64-byte fixture contains `What is 2 + 2?` followed by ASCII spaces. It uses the same client, EIF, policy, readiness cutoff and capture settings as the 65-byte refusal fixture. The cover owner computes the addressed answer with the sealed reference helper. [Refused-input controls](../uniform-exchange-refused-fixture/README.md)

Both epochs produced readiness 1, the three bytes `2 +`, EOF and successful exit. Both exchanged 1,081-byte request, 46-byte response and 32-byte receipt payloads. The two refused epochs had the same three frame lengths, readiness 0 and exit 1.

At 400.8 ms after receipt, the genuine reader had returned all three bytes. The cover reader had returned at most one. At 900 ms the genuine reader had returned EOF and the cover reader had yet to enter its EOF read. These are results for one epoch per role. [Paired replay](pair.json)

To replay, unpack `genuine.tar.gz` and `cover.tar.gz` into one directory and pass the role directories to `canonical_candidate_replay.py` with the enrolled artifacts and `--candidate-profile uniform-exchange-recipient-v1 --fixture-case boundary64 --require-private-notification --reference-binary "$bin/v3-verified-recipient"`. [Enrollment](../uniform-exchange-recipient-image.json)
