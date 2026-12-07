# Post-checkpoint decoder on a refused private input

The genuine client completed the fixed encrypted exchange for the 65-byte input, returned readiness 0 and produced zero addressed bytes. Its compiled post-checkpoint path selected the canonical refused record for the private decoder. [Signed genuine replay](genuine.json)

The trusted capture supervisor used revision `42b94b120c5281f4437bfb07f9d8c8465231f27f`. The host-side provenance records the source hashes, archive hash and signed module for this run. [Genuine supervisor provenance](genuine-supervisor.json)

The cover owner fed exactly 65 bytes to the sealed reference encoder. Both roles completed 1,081-byte request, 46-byte response and 32-byte receipt payloads. The cover used the separately sealed direct-write decoder. It consumed the canonical refused record, returned private status 65 and released zero addressed bytes. The cover supervisor read the refusal fixture from a private file. [Paired replay](pair.json) · [Cover supervisor provenance](cover-supervisor.json)

The following receipt-relative stops use the recorded read-entry and return brackets for these two epochs.

| Stop after observed receipt | Genuine bytes returned | Cover bytes returned | Genuine EOF returned | Cover EOF returned |
| --- | ---: | ---: | --- | --- |
| 400.5 ms | 0 | 0 | no | no |
| 900 ms | 0 | 0 | no | no |

At a retrospective stop of 900.5 ms, the cover EOF had returned and the genuine EOF read had yet to start. Their returned sequences necessarily differed over [900,355,770 ns, 900,651,278 ns) after their respective receipts. Both delivered zero bytes.

For replay, unpack both role archives and select `--candidate-profile uniform-decode-recipient-v1 --require-private-notification --addressed-exit-helper "$helper" --reference-binary "$bin/v3-verified-recipient"` in `canonical_candidate_replay.py`. Use `--fixture-case refused65 --private-prompt "$prompt"`, where the file contains 65 ASCII `x` bytes without a newline. [Enrollment](../uniform-decode-recipient-image.json)

The archived owner thread made one 65-byte private record write before its admission reply. Its reported successful child read 65 stdin bytes, wrote 1,052 stdout bytes and exited 0. The owner received those 1,052 bytes and EOF. The trace records transfer lengths and child termination. The trusted supervisor supplies the pipe connection and sealed executable binding. Run `check_owner_encoder_trace.py` on the unpacked cover directory to repeat this check. [Owner encoder trace result](owner-encoder.json)
