# Local launcher attribution before forwarding a request

Forty fresh Python 3.9.25 processes ran the preloaded random fixture selector with local socket peers, the production prepared Docker wrapper, its inherited PMU and the enrolled native outer byte-transfer loop. Each trial completed all seven outer flights. The draw selected the public admitted fixture 29 times and the refused fixture 11 times. The helper process checks the 65-byte input width and returns a synthetic success packet. These trials exercise launcher control and scheduling without a Nitro guest, attestation verification or model computation.

The table gives median pinned user instructions on the **launcher thread** only. Concurrent activity in the peer, Docker and marker threads is outside this counter. Callback brackets include Python scaffolding and counter reads. The probe measured about 10,000 instructions between consecutive observations. It adds observations to the collector, so its totals are specific to the probe.

| Bracket | Admitted median | Refused median |
| --- | ---: | ---: |
| Thread creation and join at the opening marker | 92,570 | 92,651 |
| Random draw and public arm report | 18,229 | 18,352 |
| Select arm and construct input path before `Path.read_bytes` | 77,803 | 77,792 |
| Read 65 bytes from the selected file | 43,014 | 43,029 |
| SHA-256 and hexadecimal encoding | 15,768 | 15,825 |
| Read fixed 154-byte request body and header through native outer helper | 116,742 | 116,734 |
| Write public request frame to fixture archive | 43,040 | 43,103 |
| End of opening marker to start of pre-request marker | 417,701 | 418,867 |

The complete between-marker ranges were **416,115–421,062** admitted and **417,071–423,215** refused. Every measured stage's ranges overlapped between the two arms. The existing fixture selection opens different public paths. These observations give no basis for attributing a multimillion-instruction difference in a separate deployment to those file reads or for treating the two path traces as identical. The named fixture captures and original random Nitro captures used different startup conditions and observation mechanisms.

Run `python3 -B profile_fixture_opening.py --trials 40` with local Docker access, the prepared image and hardware perf permissions to collect another cohort. It keeps all draws. `python3 -B profile_fixture_opening.py --replay fixture-opening-pmu.json` validates every stored pinned counter reading and prints the stage ranges and medians. `python3 -m unittest test_fixture_opening_profile` also checks missing, regressed and multiplexed sample controls. The retained host used Linux 6.18.62-127.179.amzn2023.x86_64.
