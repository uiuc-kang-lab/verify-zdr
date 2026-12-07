# Post-checkpoint decoder on an admitted private input

The genuine client completed the fixed encrypted exchange for the 64-byte arithmetic prompt, returned readiness 1 and produced the three bytes `2 +`. [Signed genuine replay](genuine.json)

The trusted capture supervisor used revision `42b94b120c5281f4437bfb07f9d8c8465231f27f`. The host-side provenance records the source hashes, archive hash and signed module for this run. [Genuine supervisor provenance](genuine-supervisor.json)

The cover owner fed exactly 65 bytes to the sealed reference encoder. Both roles completed 1,081-byte request, 46-byte response and 32-byte receipt payloads. The cover used the separately sealed direct-write decoder. It delivered the same three answer bytes as the genuine role. The cover supervisor used its built-in 64-byte private fixture. [Paired replay](pair.json) · [Cover supervisor provenance](cover-supervisor.json)

The following receipt-relative stops use the recorded read-entry and return brackets for these two epochs.

| Stop after observed receipt | Genuine bytes returned | Cover bytes returned | Genuine EOF returned | Cover EOF returned |
| --- | ---: | ---: | --- | --- |
| 400.5 ms | 3 | 3 | no | no |
| 900 ms | 3 | 3 | yes | no |

At a retrospective stop of 399.9 ms after receipt, the genuine reader had returned one byte and the cover reader zero. By 400.13 ms the cover reader had returned all three bytes and the genuine reader still had one. These observations select two stops from one pair.

For replay, unpack both role archives and select `--candidate-profile uniform-decode-recipient-v1 --require-private-notification --addressed-exit-helper "$helper" --reference-binary "$bin/v3-verified-recipient"` in `canonical_candidate_replay.py`. Use `--fixture-case boundary64`. [Enrollment](../uniform-decode-recipient-image.json)

The private encoder child returned the same 1,052-byte width on this admitted input as on the refused input. Its owner supplied 65 bytes in both captures. [Owner encoder trace result](owner-encoder.json)
