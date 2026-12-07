# A measured prefix and a private application observer

The theorem `measured_application::complete` bounds an observer's guesses in two full experiments. Each experiment starts with the same weighted law of protected states and initial public histories. It runs its own device transition law and adaptive public scheduler to a bounded prefix endpoint. A public handoff decision either starts the application from that endpoint or ends the experiment. One test receives the complete public prefix and the ordered application history, including addressed private replies. The host receives the public prefix, the public suffix projection and signals explicitly sent by the environment. The observer callbacks have no protected-state argument. [Application theorem](measured_application.rs)

The two full transcript laws are constructed separately. `own_tree` enumerates each device's own transitions, retaining both the final protected state and the public history. Stopping with `j` prefix draws unused preserves `w^j` tickets for transition width `w`. The experiment pairs each endpoint with fresh fair application bits. A closed handoff contributes the observer's test of the prefix and an empty suffix, with all of those tickets. For a live handoff, sampling initializes the world from the actual endpoint and `run` executes the original private-environment/public-host loop. The proof identifies every weighted endpoint observation with the historical protected-state evaluator. [Endpoint law](measured_application_endpoints.rs) · [Measured evaluator](continuation.rs) · [Joint experiment](joint_environment.rs)

A second enumeration follows the local coupling only while both the public outcome and the retained protected state agree. It prunes the branch at its first mismatch. A mismatch can occur with identical public bytes. Both full experiments still execute their own later decisions on these branches. The common sublaw contains the matching endpoints with exactly their original weights. Applying the public handoff to that sublaw gives the setup passed to the joint header and callback theorem. The proof bounds the difference of the two uncontrolled remainders by the mass of the divergent prefix tickets once. The identical prefix-only test on matching closed endpoints cancels.

For initial weight `s`, prefix width `w`, prefix depth `d`, application width `b` and application depth `n`, put `q = 2^(bn)`. Either full law has weight `W = s × w^d × q`. Let `B` be the first prefix mismatch weight, including unused prefix tickets. On a positive matched handoff law, let `L` and `R` be the joint theorem's two within-arm bounds, and let `ε` be its single shared-game bound in matched ticket units. The complete acceptance gap in ticket counts is at most `q × B + L + ε + R`. If the handoff law has zero weight, the suffix term is zero and requires no shared-game or calibration premise. A zero initial weight yields two zero measures. For `W > 0`, dividing the count bound by `W` gives the acceptance probability gap, and the fair-bit guessing advantage above one half is bounded by that count divided by `2W`. [Header and callback bound](joint_header_callback_bound.md)

## Finite example

The replay uses two four-way measured draws and two sixteen-way application draws. It enumerates the device columns separately and checks the shared sublaw against both full experiments. The prefix can retry, stop early, reject publicly, or hand off two different protected states under the same public event. The suffix uses ordinary response writer bytes and the prior finite example's addressed replies. Its observer's decision uses the measured history and private feedback. The prefix kernel, application oracle and callback outcomes are toy laws.

| Count | Weight |
| --- | ---: |
| Full tickets in each experiment | 16,384 |
| Matching handoffs, before suffix draws | 24 |
| Matching closed endpoints, before suffix draws | 8 |
| First private-state-only mismatches, before suffix draws | 16 |
| First mismatches involving public events, before suffix draws | 16 |
| Accepted tickets from matching closed endpoints, in each arm | 1,024 |
| Deployed and ideal accepted tickets | 8,064 and 8,296 |
| Two within-arm upper bounds | 3,396 and 3,414 |
| Shared-game gap on matching handoffs | 168 |
| Complete upper bound | 15,170 |

The observed difference is 232 tickets. The two full laws have 375 and 438 distinct transcripts respectively. Each contains a pair with the same complete public view, including every earlier environment-to-host signal, and different test answers from a notification at a second private address. Additional examples cover a zero prefix horizon, zero suffix horizon, all handoffs disabled, and input rows of total weight zero. [Finite replay](measured_application_vectors.py)

## Deployment premises

The device premise identifies each local kernel column with that device's actual one-step distribution, including protected material needed by future steps. It requires constant row weight and the same public stopping policy. The two application samplers must initialize the respective real and ideal worlds from the endpoint supplied here, with authentic deployment data and correct conditional fresh-coin laws. The chosen handoff must represent the deployed public protocol decision. The matched law may correlate public history with hidden state. Any cryptographic reduction must justify that law and the resource bounds of its implementation before using the shared-game premise. Header calibration, callback/receipt classification and a useful numerical bound require evidence for the reached matched handoffs. Numerical estimates for a deployment require those measurements.

Run from the repository root with its pinned verifier.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_measured_application.py --verus "$ZDR_VERUS"
```
