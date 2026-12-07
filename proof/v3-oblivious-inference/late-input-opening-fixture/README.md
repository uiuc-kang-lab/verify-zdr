# Two named late-input qualification attempts

The manifest lists both attempts in acquisition order. Each passed the enrolled completion verifier, launcher-tree lifecycle and swept PMU replay, detached caller checks and service/recipient identity checks. The public fixture label was supplied on the command line. The launcher deferred opening the 65-byte file until it had sent all four public flights on the same connection, observed the traced marker and taken its second detached caller sample.

| Covered user instructions | Admitted | Refused |
| --- | ---: | ---: |
| Detached caller at input opening | 51,894,688–51,894,754 | 51,863,568–51,863,634 |
| Launcher plus detached caller from opening to qualified receipt | 2,045,905–3,462,214 | 2,043,090–3,571,123 |
| Launcher plus detached caller from opening through both exits | 145,091,468–145,091,534 | 140,288,874–140,288,940 |

The two receipt intervals overlap. The two terminal intervals differ by 4,802,528–4,802,660 instructions, with the admitted capture higher. These are counts from two separate sessions with different public execution histories. They measure neither enclave's instruction stream. Under the ordinary native outer-relay schedule, 6,426–6,477 helper instructions occur between opening and receipt in each arm.

Each arm retains its ciphertext wire, signed public evidence, actual launcher events, live thread-group witnesses, restored resource report and counters. The enrolled caller-order report ties both actions to the same caller ELF. To replay, run `late_input_pair.py --native-outer ROOT OFFER_VERIFIER SERVICE_VERIFIER COMPLETION_VERIFIER` from the proof directory in the release proof image. Add `--caller-stage STAGE --caller-elf ELF` to regenerate its native ordering certificate.

The refused-minus-admitted difference from opening to the first teardown birth is +182,951 to +183,083 covered instructions. From that birth through launcher exit it is −4,985,611. Within that last interval, the last direct cleanup CLI and its descendants account for −4,990,135. The five earlier cleanup CLI families account for −2,963, the launcher accounts for +7,507, and the service and recipient managers account for +3 and −23. The last direct child runs the prepared wrapper's Docker removal command on the ordinary source path. The trace records its lifetime and descendants but has no command-line field.
