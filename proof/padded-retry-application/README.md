# Eager application comparison with bounded retries

Take one common tape containing all reserved context and coordinate words for all workers. Each coordinate uses the first word below its bound. If an earlier draw exhausts its retry budget, later reserved words still distinguish equally weighted tapes. The original roster supplies the successful trials. On a failed tape, the deployment and the eager simulator may construct different trials, including different diagnostic state, tapes and final tests. The proof runs each trial against its own world and compares the two final test bits on that same entropy tape. [Bounded rank law](../padded-rank-joint-law/README.md) · [Application theorem](retry.rs)

Let `U` be the number of full tapes, `F` the number that fail, and `C` the common multiplicity of each successful roster rank. For roster mass `M`, the denominator satisfies `U = C M + F`. The counting theorem sums over each worker’s two ordered word sequences. Its failure predicate records whether any coordinate exhausted. If the two tests disagree on `D` failed tapes, their failed acceptance counts differ by at most `D ≤ F`. Failure diagnostics can use different representations and still incur zero cost whenever their final bits agree.

For the eager simulator’s fixed public generator, `H` is the original cryptographic cost, `K` its count scale, `R` the deployment’s joint-history discrepancy against the exact-fill source, and `Q` the ideal-arm weight of the first public read disagreement. The counts of accepting tapes on the two sides satisfy

```text
|K · accepted_real − K · accepted_ideal| ≤ C · (H + K · (R + Q)) + K · D.
```

Dividing by `K U` gives the corresponding probability bound for uniformly sampled complete tapes. The successful terms come from the eager comparison on the same source law. Each failed tape enters once in the shared denominator regardless of where the retry policy stopped. [Eager comparison](../padded-eager-simulator/README.md)

Applying the theorem to a deployment requires the modeled joint law of all reserved entropy words under the conditioning used by the experiment, matching retry limits and sampler inputs, and failure constructors with the actual marginal laws of both experiments. Each side’s trial constructor must respect its own visibility of entropy bytes, protected records and public outcomes. The common entropy tape is a coupling device. An implementation whose diagnostic uses only an observed prefix can implement that constructor by ignoring the remaining words. Read errors and correlated entropy require a separate correspondence or residual.

Use the same Python, Verus and Rust environment as the rank proof. From the repository root, run the following command. [Verifier setup](../padded-rank-joint-law/README.md#reproduce)

```sh
source scripts/env.sh
python3 -B proof/padded-retry-application/check.py > /tmp/retry-application.json
```
