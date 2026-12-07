# Signing-registry query and probability budget

This calculator bounds the probability of `missing_signed_input` in the selected CryptoVerif registry game. The event means that a successful verification under a key already monitored by the game lacks a prior signing of the same original bytes under that key. It charges the event once over the complete run, however many certificate and report checks were submitted. The calculator reads the proven expression and all three reduction runtimes from the pinned result. [Registry game](../certified-signing-game/registry.cv) · [Calculator](calculator.py) · [Checked evidence](evidence.json)

```text
Psha384(time_3) + Psha384(time_2) + Nkey × Psign(time_1,Nissue) + 4 × Nkey² × Pkeycoll
```

## Resource inputs

The input contains *uniform ceilings for the entire chosen experiment*. A single historical run can illustrate a schedule. Using its counts as ceilings requires a separate argument covering every run and each applicable transformed game.

| Input | Meaning |
| --- | --- |
| `handle_issue_caps` | One lifetime issue-channel cap for each possible enrollment, indexed by the order in which the game generates the handles. Two enrollments keep separate budgets even when their public keys coincide. Unused slots may have zero queries. |
| `total_sign_cap` | Optional independent upper bound on the total number of submissions to all `sign_raw` channels. JSON `null` uses the sum of the handle caps. Every repeated signing counts. |
| `started_attempts` | Upper bound on source verifier invocations, including those represented by empty or partial query prefixes. Each attempt can contribute up to sixteen certificate checks and one report check. |
| `other_verifies` | Upper bound on every additional submission to the same registry. Include unrelated uses, calls under unmonitored keys, rejected submissions, and any submitted call outside the chosen source-prefix correspondence. |
| `sign_raw_bytes` | Upper bound on every original signing input in the chosen reduction, including inputs submitted independently of the application. |
| `other_raw_bytes`, `other_signature_bytes` | Upper bounds on the raw message and submitted signature of every additional verifier query. |

With `K` enrollment slots and `T` started attempts, the specialization sets `Nkey=max(1,K)`, `Nissue=max(1,largest handle cap)`, and `Nverify=max(1,17×T+other_verifies)`. Empty lists have maximum zero. The total query count `#sign_raw` is the smaller of the sum of the handle caps and any separately justified global cap. Padding replication parameters to one when necessary gives a conservative positive domain for the signed subtraction terms. The output reports the actual verification-count ceiling before padding as well. The indices refer to game-generated enrollments, and each signing must legally occur on its enrolled handle. A preexisting deployment key requires a reduction to those key-generation conditions. [Count proof](budget.rs) · [Game rules](../certified-signing-game/README.md)

The new source corollary applies to interleaved query prefixes of returning source invocations, retaining the full query values and the Boolean result. It proves that each source verification uses at most 16,297 original message bytes and precisely 96 signature bytes, including calls returning false. It also retains the aggregate 32,681 × T raw-byte ceiling. The original query capture appends on return. If a computational adapter has already submitted a call that has not returned and cannot be accounted for by such a prefix, cover it with the additional-query budget. The calculator reports the aggregate source byte volume separately because CryptoVerif uses maximum lengths and separate hash costs. [Source observation](../offer-verifier-queries/README.md) · [Raw-byte bounds](../offer-verifier-budget/README.md)

## Runtimes and primitive inputs

The calculator derives a shared raw verifier length `max(16297,other_raw_bytes)` and signature length `max(96,other_signature_bytes)`. Each of Games 9, 10 and 12 takes its signing message from `sign_raw(raw)` and its verifier message and signature from `check_raw(claimed,raw0,sig0)`. Game 10 copies the submitted signature with `si: signature <- sig0`. The checker replays and hashes that transformed game output. It therefore prices Game 10's `time(check, maxlength(game 10: si))` using the verification signature ceiling. It prices raw equality over both the signing and verification maxima and prices the `[1,Nverify]` index separately. The argument of `verify_index` is that range's cardinality. Hash, equality and signature checks receive byte-length ceilings. [Replay and controls](check.py)

The runtime inputs are nonnegative exact ratios expressed as JSON strings. Supply one upper bound for each labeled operation, in the time unit used by the primitive security bounds. Each price must hold for **all** inputs in its indicated domain and all applicable games. This includes the complete adversary or simulation time and the specified operation's key types, randomness, bounded and implicit arguments. Each coefficient of the printed runtime and outer probability expression is expanded as a polynomial in `Nkey−1`, `Nissue−1`, `Nverify−1` and `#sign_raw`. The evaluator checks that every coefficient in that expansion is nonnegative before substituting upper bounds. In particular, `Nkey×Nissue−Nissue` contributes `(Nkey−1)×Nissue`.

Supply four primitive certificates. Each contains an asserted `upper` probability in [0,1]. Both hash estimates require a `through_time` value covering their own derived runtime. The UF-CMA estimate also requires `through_queries` covering `Nissue`. The collision estimate has no runtime argument in the printed bound. These assertions must hold uniformly for lower resources throughout the declared domain under the game's cryptographic model. The calculator checks the argument coverage and rational arithmetic. Establishing the primitive estimates, the computational online adapter, the key-generation and confinement assumptions, the public-key identity mapping, the SHA-384 family instantiation, the actual clocks and input budgets remain the responsibility of the application reduction. The output shows each charge, their exact sum, and the sum capped at one. [Computational assumptions](../certified-signing-game/README.md)

## Using the calculator

```sh
python3 -B proof/signing-registry-budget/calculator.py template resources.json > assumptions.json
python3 -B proof/signing-registry-budget/calculator.py requirements assumptions.json
python3 -B proof/signing-registry-budget/calculator.py evaluate assumptions.json
```

Fill the nine operation price bounds in `assumptions.json` before running `requirements`. Use that output to obtain estimates valid through the reported times and query counts. Fill the four `primitive_certificates` before running `evaluate`. The Python functions `template(resources)`, `requirements(document)`, and `evaluate(document)` return the same data as the CLI.

For a reproducible arithmetic example, the following command prints a synthetic input with handle caps [2,0,4], a joint signing ceiling of five, two started attempts, three unrelated verification submissions, and distinct rational unit costs. It gives reduction times 1205/7, 5996/7 and 8882/7 and the conditional probability ceiling 13/40000. All prices and primitive estimates in this example are invented test inputs.

```sh
python3 -B proof/signing-registry-budget/check.py --example > /tmp/signing-example.json
python3 -B proof/signing-registry-budget/calculator.py evaluate /tmp/signing-example.json
```

The optional `receipt` command takes the same assumptions file followed by a second file containing the four nonnegative integers `source_weight=W`, `registry_weight=V`, `other_first_mass=C` and `scaled_projection_excess=delta`. Both totals must be positive. For a justified independent registry law with event probability at most `p`, the original theorem supplies `|real wins − ideal wins|×V ≤ C×V + G×W + delta`. The report uses `G ≤ floor(V×p)`, then floors the quotient by V and caps it at W. Each floor uses the integral ticket count of the actual laws. This result concerns the receipt observer in that theorem. The association of both laws, the other first-hit mass and the scaled discrepancy require evidence. [Receipt observer theorem](../receipt-owner-advantage/registry_law.rs)

## Replaying the proof

```sh
source scripts/env.sh
python3 -B proof/signing-registry-budget/check.py > /tmp/signing-registry-budget.json
cmp /tmp/signing-registry-budget.json proof/signing-registry-budget/evidence.json
```

The checker uses one Verus worker, checks the byte-exact parent source before appending the corollary, and replays the selected CryptoVerif game with its pinned executable and standard library. Its controls cover source and direct queries, normalized signature length, handle counts, signed resource coefficients, both hash arguments, exact fractions and ticket rounding.
