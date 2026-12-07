# Per-call resource estimates for the signed packet game

The calculator reports the 38 primitive calls in the selected CryptoVerif expression, each with its own coefficient, time alias and size arguments. The complete four-population application can give each occurrence its own justified bound. It can also leave an estimate open and report how small the remaining weighted sum would need to be for a specified guessing target. The output includes the original process SHA-256 and the stopped-issuer application receipt. [Calculator](risk_calls.py) · [Four-population application theorem](../issuer-packet-application-bound/README.md)

## Two worked resource vectors

The ordinary metered scheduler fixture completed a request and response with two configured epochs and three client attempts. Its counters in the original seven-port order were **[1, 1, 1, 1, 3, 2, 1]**. Its failed-Finish case recorded **[0, 0, 0, 0, 3, 2, 1]**. For the completed vector the three replication parameters are [2, 1, 3]. Substitution in the original 45 summands gives these total coefficients.

| Primitive assumption | Coefficient |
|---|---:|
| Hit a fixed clamped exponent | 338 |
| Equal independent clamped exponents | 16 |
| Reciprocal hash-output cardinality | 6 |
| AEAD ciphertext integrity | 30 |
| PRF | 26 |
| Hash | 28 |
| PRF-ODH | 12 |
| Encryption | 18 |

The conditional known subtotal is **354/2²⁵¹ + 6/2²⁵⁶**. This uses the selected game’s exponent law and 32-byte hash carrier. An implementation needs the corresponding conditional sampling and representation. Five primitive families remain. Within those five the nonnegative coefficients sum to 114. For one PRF leaf at `time_15` the coefficient is two, while all PRF coefficients total 26. A conditional cost bound valid at only that call must be attached to its own arguments. [Original metered execution](../packet-schedule-resources/README.md) · [Exponent law](../noise-packets/packet_exponent_law.md) · [Hash carrier](../noise-packets/packet_hash_carrier.md)

For a concrete sensitivity calculation, consider W = 2²⁰, a guessing target of 1/2, and zero outer transfers and joint arm limits. These are illustrative inputs. Treating the completed counter vector as a proved cap would permit zero packet tickets exactly when the signed probability sum is **strictly less than 2⁻²⁰**. If a common upper bound is used for all remaining active leaves, it must be strictly less than **(2⁻²⁰ − 354/2²⁵¹ − 6/2²⁵⁶) / 114**, about **8.37 × 10⁻⁹**. The checker also prices all 35 aliases for these counts using illustrative operation cost intervals [0,1] and adversary time [0,20]. That gives 189, 203 and 192 time units for time_1, time_15 and time_37 respectively. These numbers describe a sensitivity scenario. The observed scheduler run supplies the counters only. [Runnable input](metered-example.json) · [Exact results](evidence.json)

A second calculation runs the original public packet reduction fixture for every supported setup/tape ticket under both fixed challenger choices. Its logs come from the returned queue and are checked against the forwarded ports on that very execution. At six rounds the original W = 768 per arm. There are Start and Context calls, including supported silent behavior, and zero traffic calls. The expression reduces to 14 separate hash calls of coefficient two. At target 2/3 with neutral outer costs, a common bound on those calls must be strictly below **257/21,504**. Assigning 1/6 only to `P_hash(time_13)` and zero to the other unresolved calls reproduces the original illustrative allowance of **256 tickets**. The toy driver votes 512 versus 256 and reads an addressed private field. Its measured resources alone do not realize the stopped public observer of the deployed application. The zero- and four-round runs retain the unstarted and branching call sequences. [Executed fixture](capture.rs) · [Original reduction](../ideal-attestation/middle_packet_reduction.md)

## Scope of the target

For positive active masses A, B and reference mass W, set C = ABW + B dL + A dR + AB(left.limit + right.limit). Let p/q be the requested upper bound on the probability of guessing correctly. The two application orientations both fit the target if **q(C + AB ε) ≤ 2ABW p**. With nonnegative headroom the largest affordable ticket budget is K = floor((2ABW p − qC)/(qAB)). For K < W the original clipped floor is within budget exactly when W times the signed numerator is strictly less than (K+1) times its denominator. At equality an additional ticket is due. A target of one always has a trivial physical bound. A negative headroom means those supplied upper bounds cannot certify the requested target; oversized upper estimates can be improved with stronger evidence. [Checked count, sensitivity and target proofs](resource.rs)

For each printed leaf the calculator retains its own original call and argument order. A supplied estimate must hold throughout its displayed signed domain in both guessing orientations. A supplied maximum length must hold at the indicated variable in the specified transformed game. Matrix entries with `-inf` represent an absent argument; they are distinct from a real zero-length buffer. An unresolved runtime or length stays symbolic. A supplied uniform bound in that case needs to cover the entire symbolic domain. When giving operation prices, use the original runtime-envelope template. It includes the cost of the adversary and its full reduction, with one common time unit. The estimator reuses the established signed-polynomial interval rule, including lower operation costs for negative coefficients. A benchmark of one execution needs separate evidence to bound an admitted domain. [Runtime envelope](../noise-packets/packet_runtime_envelope.md)

A `schedule` basis uses the original predeclared caps. A `declared` basis accepts a tighter cap and requires independent coverage. A `population` basis accepts original addressed forwarded-call logs from **both** game worlds. Each arm must have total weight W and cover its entire positive support, including stopped outcomes. Rows can be coalesced by call sequence. Setup calls count toward the horizon and retain their replication indices. Rejections before forwarding emit no call. A forward with a silent reply still consumes a call. A declared observation stop licenses dropping the tail only when the reduction actually ceases forwarding there. The mathematical proof obtains the seven maxima from the two original complete run laws. An input file with the right total cannot by itself establish that it came from the selected driver or covered the deployment. The forward and complemented versions of this driver change only their final vote.

## CLI and replay

```sh
python3 -B proof/packet-resource-frontier/risk_calls.py inspect proof/packet-resource-frontier/metered-example.json
python3 -B proof/packet-resource-frontier/risk_calls.py assumptions proof/packet-resource-frontier/metered-example.json > /tmp/per-call.json
python3 -B proof/packet-resource-frontier/risk_calls.py evaluate proof/packet-resource-frontier/metered-example.json --assumptions /tmp/per-call.json
source scripts/env.sh
TMPDIR=/dev/shm python3 -B proof/packet-resource-frontier/check.py --check
```

Use `--sources` for a separate full checkout. A population replaces the basis with `{"mode":"population","real":[...],"dummy":[...]}`. Each row has an integer `weight` and an ordered `calls` array. Each call has its original CryptoVerif `port`, integer `context` and `session`. The seven quota names in a declared basis include the original leading #. Each per-call assumption keeps the returned scope digest, leaf ordinal and positive-coefficient flag. Fill justified upper estimates as nonnegative exact rational strings. A complete certificate also fills the zero-coefficient leaves to produce the original integer assignment. Pending leaves with positive coefficients leave the numerical allowance open. Supplying every upper bound yields an arithmetic assignment; proving the two signed CV inequalities for the legal selected real-world program is still required.
