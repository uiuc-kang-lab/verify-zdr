# Preconnected service with a fixture drawn at the input opening

The first cohort consists of two consecutive numbered trials. Each command used the same selection and relay flags, and each trial started fresh guest and caller lifetimes. Both trials completed, passed strict task-lifetime replay, and restored the prior enclave inventory, CPU pool, online CPUs and huge-page allocation. The host recorded its service socket's connected CID and port before starting the proxy. After forwarding the outer handshake it sampled the input-opening marker, loaded the public selector and drew the fixture. The host records identify the draw. Each guest signature binds its service or recipient action to that session. [Per-trial report](initial/verified.json) · [Launcher and opening order](../late-input-opening.md)

| Initial trial | Fixture drawn | Launcher at outer request marker | Launcher plus detached caller through qualified receipt |
|---|---|---:|---:|
| 01 | Refused | 5,185,151 | 6,805,866–8,653,045 |
| 02 | Admitted | 3,186,440 | 4,807,705–6,594,337 |

All counts start at the post-handshake opening. The receipt intervals are disjoint by at least 211,529 host user instructions. A difference of 1,998,711 launcher instructions was already present at the earlier outer request marker. The native outer transfer helper contributes the same 6,426–6,477 instructions through receipt in both trials. The raw measurements leave the cause of the earlier launcher difference unresolved. Two observations do not bound leakage across deployed histories. The post-opening counts for this cohort include first-use Python imports and exclude guest retirement.

The collector source for these trials is available at `9dba83e9`. The collection flags were `--random-fixture-at-opening --preconnect-service --native-outer --native-serial-service`. The campaign retained the resulting arms in their original order, including both signed sessions and their prospective thread-group data. The two independent full replays produced byte-identical reports. [Selection model](../random-opening-fixture.md) · [Verifier](../blind_opening_trials.py)

To replay from the repository root in the pinned proof environment, provide the three enrolled verifier executables and the release's staged caller sources and caller ELF.

```sh
p=proof/v3-oblivious-inference
python3 -B "$p/blind_opening_trials.py" "$p/preconnected-random-fixture/initial" \
    "$ORIGIN_OFFER_VERIFIER" "$SERVICE_OFFER_VERIFIER" "$COMPLETION_VERIFIER" \
    --caller-stage "$CALLER_STAGE" --caller-elf "$CALLER_ELF" > /tmp/preconnected-replay.json
cmp /tmp/preconnected-replay.json "$p/preconnected-random-fixture/initial/verified.json"
```

## Preloaded selector

A separate, single numbered trial used collector `35690c67`, which imports the fixture selector and its random-source module before provisioning. It drew admitted after the opening marker and completed signed and strict host replay. At the outer request marker the launcher had retired 433,232 instructions, compared with 3,186,440 in the earlier admitted trial. Launcher plus detached caller retirement through qualified receipt lay in [2,056,227, 3,588,012]. The transfer helper had the same proven schedule. Each trial used fresh public sessions and scheduling, so the difference between their measured totals cannot price the module import alone. [Preloaded trial report](preloaded/verified.json)

Replay the preloaded archive with the same verifier binaries and caller release. Pass `--preloaded-selector` and use `preloaded` in place of `initial` for both the input directory and reference report. The verifier checks the collector's setup marker in addition to the signed action.
