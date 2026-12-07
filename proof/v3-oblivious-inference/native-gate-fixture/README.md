# Addressed decoder with the native receipt gate

The decoder reads a 17-byte frame from its trusted supervisor. The source may contain an otherwise releasable answer under a zero receipt. The private pipe and the decoder belong to the protected recipient boundary. Only the selected result may reach addressed stdout. Byte zero is the qualified receipt. The remaining 16 bytes are the frozen snapshot, including when the receipt is zero. The selector reads the same three input spans in each case: one receipt byte, then two eight-byte loads. It writes two eight-byte spans for the effective record. The disassembly fixes 19 instructions in the selector and 23 more through the call into the two-slot decoder. An uninterrupted complete output write gives 46,107,129 instructions from selector entry through `exit_group`. The kernel still receives the authorized output length.

## Local instruction counters

Two balanced 64-trial runs counted retired user instructions from exec through exit on CPU 5, with the parent on CPU 8. Each 4-trial block contains each case once. A is an admitted empty answer, B admits a two-byte answer, C withholds B's exact record, and D withholds the canonical dummy. The collector checks the output bytes, exit code and that enabled counter time equals running time.

| Within-block difference in whole-process instructions | First run, min / median / max | Repeat, min / median / max |
| --- | --- | --- |
| C minus D, same zero receipt and same empty output | −253 / 4 / 269 | −377 / −24 / 318 |
| B minus C, same frozen record and different receipts | −187 / −20 / 223 | −473 / −30 / 362 |

Identical inputs also varied between trials. The native path check begins at selector entry. These whole-process samples include executable startup and input acquisition and do not establish a deployment distribution. [First run](first.csv) · [Repeat](repeat.csv) · [Collector](../measure_addressed_exit.py)

## Reproduce

A fresh `build.sh DEST --common-refusal-recipient` builds and checks the gated helper alongside the client. The receipt-gated cover launcher selects that adjacent executable when present and passes its expected digest into the observer. Replay selects it when the capture identifies its digest. To add it to an older stage, run `build_addressed_exit.sh "$stage" "$dest" --receipt-gate`. The enrolled output is `v3-addressed-gate` with SHA-256 `e113ddf82b3d1792db69e5e0caf1a26d931634cd1764b84e18a7601c16b2deb8`. Run `python3 -B check_sidecar_gate.py "$helper"` from this proof directory. The Linux controls test both authenticated receipt values, split frames and strict rejection of truncated frames. Reproduce the local counters with `sudo python3 -B measure_addressed_exit.py "$helper"`.

## Paired Nitro captures

Each new non-debug cover epoch ran the sealed gate at revision `a4c60c35` and used the same enrolled client as its archived genuine counterpart. The admitted decoder read 17 bytes and wrote the three bytes `2 +`. The refused decoder read 17 bytes, wrote zero bytes and exited with status 65. The guest signs the service offer. The supervisor supplies the local syscall and clock evidence.

| Case | One feasible common schedule relative to receipt | One feasible common schedule relative to public cutoff |
| --- | --- | --- |
| Admitted | Publish at 399,564,335 ns, close at 899,443,259 ns | Publish at 500,488,990 ns, close at 1,000,461,747 ns |
| Refused | Close at 899,131,142 ns | Close at 1,000,597,066 ns |

The addressed reader also performed different work for the two authorized output lengths. In both admitted traces its read returns were 1 byte, 2 bytes, then EOF. In both refused traces its first read returned EOF. These observations are part of the recipient interface. The reader can also stop after any prefix. [Read loop](../dispatcher_reads.py)

Each column independently compares the same two runs under the indicated clock origin. These intervals permit common effects for these pairs. The frequency of distinguishable effects across deployments remains unknown. [Admitted replay](admitted/pair.json) · [Refused replay](refused/pair.json)

To reproduce both reports, use the [paired replay command](../common-refusal-pair-fixture/README.md#reproduce), set `folder="$p/native-gate-fixture/$label"`, set `helper="$bin/v3-addressed-gate"`, and add `--require-presealed-sidecar`. Keep the genuine archive from the original command. The provenance files identify both capture revisions and the archive digests. [Admitted provenance](admitted/provenance.json) · [Refused provenance](refused/provenance.json)

## Comparing both clock origins together

For one pair of executions, choose one actual final-close time in each arm's bracket, and likewise one publication time if there were bytes. Score that choice by the largest absolute genuine–cover difference across those effects, using both cutoff-relative and receipt-relative times. Lower scores mean closer schedules. The exact minimum over feasible ordered times is positive in both archived pairs.

| Pair | Genuine receipt after cutoff | Cover receipt after cutoff | Smallest possible maximum difference |
| --- | ---: | ---: | ---: |
| Admitted | 101,377,361 ns | 100,918,710 ns | 229,326 ns |
| Refused | 101,829,017 ns | 101,244,949 ns | 292,034 ns |

The admitted receipts differ by 458,651 ns relative to cutoff. Any proposed publication difference relative to cutoff changes by that amount when expressed relative to receipt. At least one absolute difference must therefore reach 229,326 ns. The verified construction gives actual choices inside the brackets attaining that lower bound for publication and close together. The same calculation applies to the refused pair's close. These distances come from the supervisor's clock samples in individual runs. The active game permits disclosure of observed receipt time. Its simulator can therefore condition its schedule on that time. A deployment advantage requires a bound on the resulting joint observations.

Current paired replay emits the optimizing times in `joint_origin_pipe_schedule` when `--compare-pipe-windows` is selected. Each stored `pair.json` retains the output of its original replay revision. [Comparison](../pipe_probe_windows.py) · [Optimality proof](../staged_joint_view.rs)

### Can one receipt-aware timer fit these runs?

Consider an effect scheduled at the later of two instants, the public cutoff plus a fixed floor and the disclosed receipt time plus a fixed delay. Both constants are nonnegative and shared across roles. For an effect with no bytes to publish, only the close rule applies. To fit one effect across the runs, take the smallest cutoff-relative upper endpoint as the floor and the smallest receipt-relative upper endpoint as the delay. Any fitting constants are at most these two values. If their predictions fall below any lower endpoint, this family cannot fit all the brackets.

For the four current executions, a publication floor of 500,539,868 ns and receipt delay of 399,621,158 ns fit both nonempty outputs. A close floor of 1,000,557,511 ns and receipt delay of 899,638,801 ns fit all four closes. In both admitted executions the predicted publication precedes the predicted close. These fits use the permitted receipt timestamp and one pair of constants per effect. They describe feasible schedules inside the recorded brackets. The deployed publication stage uses a 500,000,000 ns cutoff floor and a 2,000,000 ns receipt visibility delay, and also waits for the private source. Writer retirement targets 1,000,000,000 ns after cutoff. The fitted constants describe observed effects after scheduling and I/O. Their ability to predict a new epoch has yet to be established. [Publication stage](../staged_dispatch.py) · [Retirement timer](../writer_retirement.py)

Adding all three earlier cover epochs and reusing the original genuine epochs leaves a fit for close. For publication, even the latest predictions consistent with every upper endpoint miss a lower endpoint by 61,715 ns. This comparison pools different enrolled helper or supervisor versions. It limits transporting one set of parameters across versions.

From the proof directory run:

```sh
python3 -B pipe_probe_windows.py native-gate-fixture/{admitted,refused}/pair.json
python3 -B pipe_probe_windows.py native-gate-fixture/{admitted,refused}/pair.json common-refusal-pair-fixture/{admitted,refused,presealed-admitted}/pair.json
```

Predictions follow the order of the input files, with genuine before cover, omitting absent publications. The verifier proves existence of nonnegative constants is equivalent to the extreme pair fitting every bracket. [Timer proof](../staged_joint_view.rs) · [Enumeration and archive checks](../test_pipe_probe_windows.py)

### Timing uncertainty at an adaptive stop

A timer can hit a bracket while the actual effect occurs at its other end. The covering timer minimizes the largest absolute prediction error over **every** integer cut in each training bracket. All times below are in nanoseconds. For each effect, replay chooses one cutoff floor and one receipt delay shared by genuine and cover.

| Effect | Cutoff floor | Delay after disclosed receipt | Smallest covering radius |
| --- | ---: | ---: | ---: |
| Publication, both admitted epochs | 500,762,841 | 399,391,425 | 279,796 |
| Final close, all four epochs | 1,001,768,648 | 900,174,728 | 1,406,679 |

For a proposed radius `e`, the timer must predict at most `lo + e` and at least `hi - e` in every bracket. This bounds both timer parameters. Choosing the largest parameters allowed by the lower endpoints yields the latest permissible predictions in every row simultaneously. The verifier proves the computed radius is achievable and that every other nonnegative parameter pair covering all the endpoints needs at least that radius.

If the timer predicts an effect at `t` and the actual cut is within radius `e`, its visibility can differ only during `[t - e, t + e)`. The stopped-game proof checks the operation at each reached host and recipient step. A byte count on an empty body cannot distinguish final close. A poll for hangup can. The proof retains the cursor, read limit, pending calls, error returns, host observations, and deliveries to other addresses. At each addressed probe the theorem reads the qualified receipt already present in each writer history, translates each timestamp to its public cutoff, and checks equality of the disclosed bit and offset. Until receipt, it compares the empty pipes and their close states directly. A credited execution must match the public observations and other deliveries, and any phase uncertainty must leave the chosen recipient reply unchanged. A host-only operation requires no comparison of the hidden pipe at that step. Under those conditions the complete stopped histories are equal and the pair qualifies for the existing joint advantage bound. The parameter pairs above preserve publication-before-close at every receipt offset and do not require either nominal effect to occur before receipt disclosure. [Covering timer and stopped game](../staged_joint_view.rs) · [Replay](../pipe_probe_windows.py)

### Fresh admitted cover with the timers held fixed

The four training executions fixed the covering timers above before launching another non-debug admitted cover on the same capture revision, private record, client and helper. Strict paired replay reuses the archived genuine execution. The new cover again returned `2 +`. Its cutoff-relative publication bracket was [500,504,088, 500,947,566] ns. The entire bracket fits the frozen publication band. Its final-close bracket was [1,000,284,294, 1,000,496,162] ns. The prediction was 1,001,768,648 ns, giving possible absolute errors from 1,272,486 to 1,484,354 ns. The far endpoint exceeds the frozen radius by 77,675 ns. The actual close could still have fallen inside the band. This one fresh cover tests the rule on the same private case and provides no deployment-wide failure rate.

Run `python3 -B pipe_probe_windows.py native-gate-fixture/{admitted,refused}/pair.json --holdout native-gate-fixture/holdout-admitted/pair.json`. To reproduce strict paired replay, use the admitted genuine archive, the original admitted private record and the held-out cover archive with the same native-gate flags. [Paired replay](holdout-admitted/pair.json) · [Frozen-timer evaluation](holdout-admitted/evaluation.json) · [Provenance](holdout-admitted/provenance.json)

### Moving input framing and decoder launch before the request

The admitted cover used the raw 64-byte prompt CLI at revision `65190195`. The owner read 65 bytes and then EOF from its mounted private record. The native gate consumed 17 bytes and delivered the same three bytes as the archived genuine execution. For replay, recover the raw prompt with `tail -c +2 native-gate-fixture/admitted/private.record > raw` and use `--private-prompt raw` with the admitted genuine archive. [Paired replay](preframed-admitted/pair.json) · [Provenance](preframed-admitted/provenance.json)

The refused cover used revision `07933ce2` and the original refused private record. The supervisor forked decoder PID 10 before client PID 15. The recorded decoder start preceded request forwarding by 1.683 seconds. Both roles delivered zero bytes. Replay the refused genuine archive and this cover with the native-gate flags and `--require-prelaunched-sidecar`. Starting with `c8e4de8b`, that flag also requires the decoder fork to precede creation of the particular pipe used for addressed publication and final close. This rules out inheriting either end at decoder birth. [Paired replay](prelaunched-refused/pair.json) · [Provenance](prelaunched-refused/provenance.json)
