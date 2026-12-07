# One signing-game event for interleaved offer verifications

The application theorem allows certificate and report checks from different offers to interleave. Consider an ordered record of signer enrollments, exact signing inputs and verifier calls. Embed each check of an approved offer at its actual position in that record, preserving the public key, message, signature and order. If the pinned root is enrolled at its first check, the theorem gives three possible outcomes. [Source theorem](../offer-signing-history/history.rs) · [Registry theorem](registry.rs)

- Every certificate and the report were signed by enrolled keys before their respective checks.
- The signing game's missing-input event occurs somewhere in the execution.
- A signer previously signed the exact child certificate, and the subject derived from those signed bytes was still unenrolled when the next check occurred. Each prior check up to and including that delegation has an earlier issuance by an enrolled key.

Verus proves that looking up enrollment and issuance strictly before a verifier call gives the same result as advancing two tables through the events in sequence. Once a missing-input event occurs, later enrollments or signings cannot erase it. The single table flag covers all embedded offers in an execution, including offers with the maximum 17 checks. There is no additional union bound per certificate. [Table correspondence and time cuts](registry.rs)

For the registered honest-key signing game, CryptoVerif bounds the probability of that flag by

```text
Psha384(time_3) + Psha384(time_2) + Nkey × Psign(time_1, Nissue) + 4 × Nkey² × Pkeycoll
```

The hash, signature and key-collision terms are primitive advantages. The key count and per-key signing limit are game budgets. The three checked time definitions include the verifier-query count and raw input sizes. The separate two-certificate games demonstrate closed enrollment and explicit external delegation. [Signing games and exact reduction times](../certified-signing-game/evidence.json)

Applying the bound to a deployment requires an efficient adapter that submits the actual verifier queries online, including the queries from unsuccessful attempts in its budgets, with the same signed inputs, signer identities, check decisions and time ordering. A faithful authority must account for every signing oracle available under those keys and its actual enrollment policy. The tables are part of the reduction experiment. The model does not give the application simulator access to a private issuer log. Physical issuance, fixed primitive instantiation, native execution and the other terms in the application security bound remain separate. [Deployment obligations](../../assurance/APPLICATION-PROOF.md#remaining-proof-obligations)

## Replay

From the repository root, run both commands with the pinned tools.

```sh
source scripts/env.sh
python3 -B proof/certified-signing-game/check.py > /tmp/certified-game.json
cmp /tmp/certified-game.json proof/certified-signing-game/evidence.json
python3 -B proof/offer-signing-reduction/check.py > /tmp/registry-reduction.json
cmp /tmp/registry-reduction.json proof/offer-signing-reduction/evidence.json
```
