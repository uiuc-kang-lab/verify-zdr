# Replay a finite end-to-end application bound

The replay derives the measured prefix masses, checks the setup witnesses for the device and reference arms, and reports a bound on the difference in acceptance probability. It also reports the success probability for a fair hidden-bit guess. Each result applies to the public observer, input distribution, scheduler, primitive estimates and continuation budgets represented by the case.

From the repository root, generate the finite example and replay it.

```sh
python3 proof/ideal-attestation/check_application_bound.py --example > /tmp/verify-zdr-case.json
python3 proof/ideal-attestation/replay_application_bound.py /tmp/verify-zdr-case.json
```

The example starts with 16 equally weighted prefix outcomes. Twelve share an open handoff and two share a closed stop. One first differs in protected state with the same public reply, and one first differs publicly. A histogram over public histories alone could match 13 open tickets. The shared prefix actually matches 12. Four suffix tapes give 64 tickets per arm. The left setup certificate charges one original ticket, which contributes four suffix tickets. With the example's artificial primitive estimates and three tickets of continuation allowance, the theorem gives an acceptance gap of at most **23/64**, or fair-bit guessing success of at most **87/128**.

## Supply a finite case

* `measurement` supplies the initial weighted states and public histories, the finite step count, the joint transition counts at each reached state and action, a public scheduling decision by history, and a public handoff decision at each endpoint. Each outcome identifies both the next protected state and the next public event on each side. The two arms continue independently after the first difference. An early stop retains every unused suffix of the prefix tape. State and event identifiers need a lossless interpretation for the application being evaluated. [Prefix input format](measured_prefix_kernel.py)
* `measurement.extract` supplies the scheduler snapshot, challenger state and remaining ordered words at reached endpoints. An open handoff needs the full extracted state. A scoped comparison can omit the protected state of a closed handoff. For strict comparison both open and closed endpoints need their full state.
* `acquisitions.left` is the device comparison and `acquisitions.right` is the reference comparison. In each comparison, `population.left` contains the acquired packet runs and `population.right` contains the measured runs. Each row has its original integer weight, the ordered public attempts, the end reason, the full public label, the gate and the retained state. The replay checks the measured marginal against the corresponding projection of the shared kernel, including weights. Equal atoms may be split across multiple records. Supply a certificate to replay a particular allocation, or set it to `null` to construct and check one. [Finite certificate format](setup_population_certificate.md)
* `application` supplies the sequential resource horizon, per-round public and private allowances and the signed packet-risk inputs. Set `application.prefix` and both `arms.*.setup` slots to `null` so the replay can fill them. Each arm’s suffix bit count and setup limit must agree with the application. Open acquired runs must retain enough words for every suffix round. If the measured prefix has no matched open handoff, set `acquisitions`, `application.arms` and `application.packet` to `null`. An empty experiment has zero ticket mass and undefined normalized probabilities. [Units and arithmetic](../noise-packets/application_risk_calculator.md)

The first-difference calculation counts unequal protected states even when a public observer cannot distinguish them at that step. The public overlap check groups complete histories, totals repeated rows and takes the smaller measured count in each cell. Summing the open cells bounds the surviving handoff mass. Summing the closed cells bounds the common stopped mass. The Verus proof uses the two original measured endpoint laws and the same gate as the application. [Measured overlap theorem](measured_history_overlap.rs) · [Prefix definition](measured_application_endpoints.rs)

The represented-setup theorem allows weighted rows to be reordered, split into unit records or combined when their full signatures agree. The signature includes the public attempts, stop reason, complete label and gate. At a live handoff it also includes the scheduler snapshot, challenger state and remaining words in order. On the measured side, a common public decoder and stop rule recover the attempt information from the complete history. The acquired side needs its original joint record because a public label may discard attempt details. [Represented setup theorem](represented_setup.md)

## Check public acquisition records

The recorded evaluator compares the full public rows of each acquired population with documents emitted by the same execution that produced the retained session. It checks requests and stops against one shared policy on the observed histories. In particular, two different first challenges at an empty history require separate fixed-policy cases. The capture contains public attempts, labels, stop reasons and weights. An open handoff still needs separately justified protected-state evidence.

```sh
python3 proof/ideal-attestation/check_recorded_application_replay.py --example > /tmp/verify-zdr-recorded-case.json
python3 proof/ideal-attestation/replay_recorded_application.py /tmp/verify-zdr-recorded-case.json \
  proof/ideal-attestation/recorded_setup_export_samples.json \
  proof/ideal-attestation/recorded_setup_export_samples.json
```

This command reuses the deterministic software fixture for both arms and supplies an illustrative one-event measured device. The existing fixture format emits one public label for the entire setup. Six of its seven weighted runs complete two attempts. When the measured format uses one event per attempt, all six must incur a public discrepancy before handoff regardless of the retained state. The replay checks this lower bound against the actual certificate. A deployment using multiple attempts needs evidence for its own measured framing and visible history. [Public capture theorem and scope](recorded_setup_export.md)

## Combine distinct setup policies

Use one conditional case for each positive-weight policy seed. A seed fixes the policy before interaction. That policy may still respond to earlier public events. The device and reference arms must use the same seed distribution. Evidence for a future secret draw must preserve the information available when the draw occurs.

To evaluate multiple captured cases with different ticket totals, run the recorded mixture example.

```sh
python3 proof/ideal-attestation/check_recorded_policy_mixture.py --example > /tmp/verify-zdr-seeded.json
python3 proof/ideal-attestation/recorded_policy_mixture.py /tmp/verify-zdr-seeded.json
```

For each live conditional case, the input includes the two public captures and the application instance. A wholly stopped case can supply null captures. The example combines a seven-ticket case with acceptance gap at most 3/7 and an eight-ticket case with gap at most 1/8. With seed weights one and three, the mixed acceptance gap is at most 45/224. Changing the probability of selecting a seed changes the experiment. [Policy-mixture theorem and observer assumptions](policy_mixture.md)

## Bound the application from closed public histories

A closed setup ends the application with an empty suffix. A fixed observer must therefore give the same verdict to two closed runs with identical complete public histories. On each such history, take the smaller of its device and reference weights. Sum those minima to get the common closed weight `C`. With equal total weight `T > 0` per arm, the acceptance gap is at most `(T - C) / T`, and fair-bit guessing succeeds with probability at most `1 - C / (2T)`. This applies even when the protected states on those runs have already diverged and the observer distinguishes every other ticket.

```sh
python3 proof/ideal-attestation/check_closed_public_replay.py --example > /tmp/verify-zdr-closed-prefix.json
python3 proof/ideal-attestation/replay_closed_public_application.py kernel /tmp/verify-zdr-closed-prefix.json
```

The example has seven equally weighted tickets. Every joint ticket diverges. Four still end with the same public denial on the two columns. The remaining three give an acceptance gap of at most `3/7` and guessing success of at most `5/7`. These are bounds for the supplied finite law.

Use `tables <file>` for two exact public endpoint marginals. The JSON object has `left` and `right` arrays. Each row contains the complete `history` array, Boolean `handoff` and nonnegative integer `weight`. The two arrays use common weight units and the same public gate. The checker aggregates repeated histories and reports null probabilities for an empty population. A deployment must establish each table’s correspondence to its actual full endpoint law in the observer’s model. The evidence must cover every visible field and justify the weights, including executions outside any recorded sample.

Use `case <file>` with the full application input described above to take the tighter of the closed-history bound and the packet-and-setup bound on that same experiment. The latter carries the full application theorem’s additional premises. The standalone `kernel` and `tables` calculations require no estimates for live suffixes.

## Replay one event per completed attempt

The executable `attempt-event-v1` format emits each attempt’s request, result, returned offer, public scheduler operations and addressed packet arguments and replies. The recorded end follows from the public horizon and the observed results. In the five fixture occurrences, the old stop summary and the per-attempt format agree on the ordered attempts, end, handoff, and weights. Both fixtures resume the existing suffix on the retained session. The two formats expose different information to an observer.

```sh
python3 proof/ideal-attestation/check_attempt_event_application.py --example disjoint > /tmp/verify-zdr-attempt-case.json
python3 proof/ideal-attestation/replay_recorded_application.py /tmp/verify-zdr-attempt-case.json \
  proof/ideal-attestation/attempt_event_format_samples.json proof/ideal-attestation/attempt_event_format_samples.json
```

The comparator selects an initial ticket with the fixture’s weight and advances deterministically one completed attempt at a time. Both columns use the same requests on a shared public history. Against this finite comparator, the change takes the public framing discrepancy from six of seven tickets to zero on each arm. Four tickets stop, and three hand off. The acquired data are public. The replay separately models all three open protected states as disjoint, giving a conditional acceptance gap of at most `3/7`. The `equal` example models all three as equal and yields zero with the fixture’s illustrative packet and suffix inputs. Both figures describe the constructed comparison. A deployment requires its own observed laws, private initializer correspondence and suffix evidence.

## What still needs release evidence

The deployment must justify the input transition law on every reachable history, the issued and acquired attempts, their framing and labels, the extracted live state, the common policy and observer, both signed packet orientations, and the per-round public and private costs. The primitive estimates must apply at the full adversary runtime and signed query bounds. A finite sample by itself establishes counts for the sampled population. Applying those counts to deployment requires separate evidence for their weights and coverage. Digests in the report identify the case and generated or supplied certificates.

The archived offer-wire rejection reaches a real client with a historical AWS document. The paired service runs record downstream behavior after attestation was supplied. The archives do not cover one common deployment setup population with justified ticket weights and retained states. Qualifying either service profile still requires the operator's signed release, independently pinned public verification key, recorded EIF measurements and matched trusted client. [Offer-wire evidence](../offer-wire/README.md) · [Paired service traces](../model-decoder/interleaved_peers.md) · [Release procedure](../../tee/RELEASE.md)
