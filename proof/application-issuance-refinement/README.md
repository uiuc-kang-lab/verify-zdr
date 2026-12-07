# Causal issuance in the adaptive application setup

The original adaptive setup can prepare its complete restricted authorization query using only a public prefix. A simulator with access to that same scoped issuance capability can ask for the correct claim before it learns whether permission is granted or what evidence is returned. The model allows the key, challenge, timing of a stop, and subsequent requests to depend on earlier public replies. [Proof](refinement.rs) · [Adaptive experiment](../ideal-attestation/multi_context_setup.rs)

## What the simulator knows when it queries

The executable `prepare` reads the public request and the setup's actual scheduled events and packet replies. In the first setup, it inspects the Context packet at index 1 and the recorded Context/Output acknowledgement at event index 4. Later setups use indices 0 and 2. The packet must be an actual Context call at that address and session zero with a present 32-byte key. The challenge must have 32 bytes. The original bootstrap enforces its configuration and limit checks before the scheduler reaches this prefix.

At the actual program point immediately before issuing, the proof checks that this predictor yields precisely the claim passed to the provider. This includes the contextual key, challenge, context identifier, four deployment fields, request/response limits, and the digest of the production binding preimage under the issuer's specified digest. The postcondition also gives the converse across every return branch. If the predictor produces no query, this attempt makes no authorize or document call. The proof derives these facts from the original decision order and journal. It permits an authorization denial, a repeated challenge and an already populated issuer history.

The ideal experiment's `Propose` receives at most the public events through this acknowledgement and the packet prefix through the Context reply. The machine-checked prefix theorem allows arbitrary later events and packets in the stored history. Truncating to that cutoff leaves the query unchanged. An issuer without permission to see an application's request body, private answer, traffic keys, or future messages needs none of them to compute this query. The request in this theorem is the **public setup request** containing a challenge, release configuration, and limits.

## After the query

The existing program authorizes first and issues once only when it receives the scoped permit. The proof reconstructs the following ordered observations of the actual issuer.

| Reached outcome | Reconstructed scoped operations |
| --- | --- |
| Ends before the query | Empty |
| Permission denied | One denied authorization |
| Permit followed by no document | Authorization, then unavailable |
| Empty or oversized document | Authorization, then malformed |
| Valid-size document used to form an offer | Authorization, then the exact evidence bytes after the 176-byte offer header |

The last row includes failed Prologue delivery after offer formation. The adaptive experiment's public projection records formed offers even on those paths. An empty result and an oversized result can share the malformed category. The model keeps the original provider operations internally and proves the equality **after** this specified projection.

The strengthened `multi_context::run` reconstructs the whole normalized operation sequence from the projected attempts for every legal initial scheduler, queue and sealed challenger with the original word reservation. It retains the prior issuer sequence. Every prefix is irrevocable, all attempted contexts together generate at most twice as many scoped operations as attempts, and equal public histories have identical normalized operation suffixes even if the two initial issuer histories differ. The stage adds erased proof statements to the existing bootstrap and loop. The checker verifies that removing those statements restores the pinned parent stage byte for byte.

The `reached_ideal_round` theorem instantiates the existing joint experiment's typed `Propose` and `Publish`. Its public output, appended to the issuer's prior observation, equals the original normalized activity through that attempt. It preserves the private replies produced by the ideal functionality. A reached query requires the functionality to supply the actual normalized provider result. A query that is never reached needs no agreement about the functionality's release.

The stateful replay threads that same functionality's state through every attempted context, with arbitrary private commands and coins indexed by the actual prefix. If the whole normalized log differs from the source, `differing_setup` gives a reached query at which the properly threaded functionality supplied a different normalized outcome. Equal per-round marginal distributions alone do not meet this condition. The theorem fixes the reached public schedule for this comparison. An application-level coupling still has to account for how a difference would change subsequent public scheduling.

## Remaining conditions

The measured provider must authorize that exact context and key and return the specified normalized result with its deployment's actual joint law. The theorem supplies the query and conditional observation equality. It supplies neither signing authority nor a distribution for successful, refused, missing, or malformed replies. Timing, device interactions outside this scoped interface, other signers, and the contents or length of discarded malformed bytes are outside the modeled projection. The simulator needs the listed setup fields and the ordered public feedback. A wire-only observer may see less than this application interface. The conclusion concerns modeled setup and its prefix observation; the native transport, challenge entropy, CryptoVerif game realization, computational costs, and private continuation still require their own bounds.

## Replay

Use the repository's pinned offline Verus and Rust tools. The checker builds the prerequisite exports, verifies the whole augmented crate with `--no-cheating`, runs semantic mutations and executes the Rust predictor on the actual adaptive loop using the existing local public provider fixture. Scratch space must fit the staged Verus dependencies. Set `ZDR_EXEC_TMP` to an executable directory if `TMPDIR` is mounted noexec.

```sh
source scripts/env.sh
python3 -B proof/application-issuance-refinement/check_issuance.py > /tmp/application-issuance.json
cmp /tmp/application-issuance.json proof/application-issuance-refinement/evidence.json
```
