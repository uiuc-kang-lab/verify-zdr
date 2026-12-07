# Honest worker prices with adaptive corrupt endpoints

Fix the honest registrations and the corrupt registry before enrollment. For the mixed execution below, switching the traffic arm costs the original cryptographic fees of the honest registrations. Running the corrupt algorithms adds work and queries to the induced testers. With no honest registrations the two acceptance counts are equal and the cryptographic fee is zero, even when the corrupt callbacks perform queries. [Mixed execution and comparison](mixed.rs)

A corrupt registration has its own input, retained state, an operation that obtains a currently authorized result, and a callback that may return a public message or take a silent step. A scheduler chooses among registered corrupt endpoints using the public history reached so far. Its selection may depend on earlier honest worker views and earlier corrupt outputs. A selected callback receives its own state, input, result and the reached public history. The proof preserves the private state at every other address. The final corrupt observer may inspect its own registry’s retained states. Honest registrations use the original worker projection to derive their public views. Honest transport state and secret rows never occur in corrupt callback arguments.

The proof runs this mixed experiment directly and separately constructs a tester whose input is just the honest public views. By replaying the reached corrupt turns it recovers the same public history, private corrupt states and operation trace as the mixed experiment, in either arm. Applying the original worker comparison to that tester charges exactly the registered honest workers. A finite independent outer lottery may select corrupt tapes or exterior environments using the same weights in both arms. For a fixed exterior, if each honest worker satisfies its original supported tester ceiling of εᵢ, the normalized difference in acceptance probabilities is at most Σᵢ εᵢ whenever the honest roster mass is positive. [Original worker fees](../padded-worker-population/workers.rs) · [Price and normalization](price.rs)

## Tester work

A trace records local operations and oracle queries. Each trace entry consumes one unit of modeled time, and a query also consumes one query unit. The ledger includes scheduler selection, reached authorization, the selected callback and final voting. During a worker hybrid, later honest policies can require recomputing earlier corrupt state. The induced tester charges every such replay and the final replay. For one honest challenge the theorem also charges policy preparation once and replay work for each observer invocation, including repeated probes on different public challenge views. Native execution times, other honest simulations and primitive reduction overhead must be added when setting the primitive time and query ceilings. [Trace accounting](work.rs) · [Original challenge tester](price.rs)

## Correspondence and scope

The theorem fixes the same corrupt code, initial state, input, result authorization semantics and exterior law in both arms. The registered result operation must implement the ordinary endpoint’s lawful result release using only information available at that cut. A deployed cryptographic price also needs evidence that the callback and selector traces account for their actual execution costs. These are explicit interpretation premises of the supplied functions. The mathematical comparison alone does not certify arbitrary callback code, an operating system or a concrete deployment.

The model permits a finite number of scheduled corrupt activations before, between and after complete honest worker views. It does not provide within-flight interleaving of those callbacks with a single honest worker’s individual byte observations or adaptive corruption of an honest transport. The exterior random tape must be independent of the honest secret tickets, conditional on the common public setup represented by the fixed experiment.

## Reproduce

Use the pinned native Verus setup for the roster. The checker authenticates the original price inputs, rebuilds the boundary and roster, compiles the joined proof, and rejects six semantic mutations. [Checker](check.py) · [Receipt](evidence.json) · [Toolchain setup](../padded-rank-joint-law/README.md#reproduce)

```sh
source scripts/env.sh
python3 -B proof/padded-mixed-roster/check.py > /tmp/mixed-roster.json
```
