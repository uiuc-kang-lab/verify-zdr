# Packet authentication costs

CryptoVerif 2.13 proves two injective receive correspondences on the original replicated real/length-dummy packet game. This checker replays that game twice, extracts the exact bound attached to each typed conclusion, and converts a supported bound into integer failure mass on a finite experiment. [Original conclusions](conclusions.json) · [Verifier](check.py)

| Query | Receive event | Required send event | Last primitive cost |
| --- | --- | --- | --- |
| `initiator_receives` | `rcvd_msg_initiator` | `sent_msg_responder` | `P_hash(time_33)` |
| `responder_receives` | `rcvd_msg_responder` | `sent_msg_initiator` | `P_hash(time_34)` |

Both sides use the same 13 quantified arguments in identical order. They bind the responder public key, prologue, initiator public ephemeral, first handshake payload and ciphertext, responder public ephemeral, second handshake payload and ciphertext, responder receive and send traffic keys, counter, transport ciphertext, and transport plaintext. The game context index itself is absent from the event tuple. The checker matches the quantified types and both event heads against the proof output, then checks all four event sites against the generated process. [Source and transcript checks](conclusion.py)

## When the events occur

The initiator's honest-session flag is true. The responder takes the honest traffic branch when the received initiator ephemeral matches an honest initiator's public ephemeral in that same context under the model's `pow8` test. The other branch publishes the model's leak and has no protected responder traffic continuation. Both roles require successful handshake processing. Generated honest handshake payloads are empty, and handshake decryption checks the received payloads.

An honest send accepts counter zero, checks equal plaintext lengths in the real/dummy choice, and uses a per-context, per-side, per-instance sent-counter table. It emits the ciphertext and the selected plaintext under the directional traffic key. A receive rejects a nonzero or previously consumed receive counter. It inserts the counter before opening with empty associated data and emits a receive event only after successful decryption. The argument recorded as plaintext is exactly that decryption result. The process, the shared game bit, the dummy encoders, the `pow8` honesty rule and the primitive assumptions are part of this result. [Packet model](../noise-packets/LENGTH-DUMMY-GAME.md)

The measured failure event in this component is failure of the named CryptoVerif correspondence on a run of its game, for one feasible adversary. Applications that test every prefix, choose a stopping rule, condition on successful sessions or classify origins by a partial tuple need an argument connecting their event to the correspondence for the relevant adversary and law. The game samples one uniform secret bit before replicating contexts. The printed correspondence is unconditional over that bit. For a selected subpopulation S embedded in the full finite game law, its integer bad mass is at most the whole-game ticket cap. Its conditional probability bound uses that cap divided by S's own positive mass, clipped to one. This lane did not run a fixed-original-bit game. A finite application histogram alone supplies no such reduction.

## Exact expressions and resource scope

Each expression has 35 distinct primitive applications or reciprocal leaves, and expands into 40 monomials. For each direction Z3 verifies a polynomial identity over the reals between the original outer expression and the executable decomposition, treating every distinct primitive application and cardinality as its own variable. The two reported outer expressions differ in their last hash call. The displayed definitions of `time_33` and `time_34` are byte-identical in this version. The two names and their respective statements stay individually bound. The shared-bit secrecy claim has its own coefficients, time aliases and encryption terms. The packet receipt correspondence is also a separate result. [Statement extraction](conclusion.py) · [Polynomial check](polynomial.py)

The ledger records the full original probability strings. Definitions of shared time aliases are taken byte-for-byte from the pinned length-dummy receipt. The two additional aliases are recorded in the ledger and checked against each fresh transcript. Every output template includes its 32 reachable time definitions and all exact primitive-call arguments, including signed polynomials, `-inf` where emitted by the prover, `maxlength(game …)` terms and the model's length functions. [Shared alias definitions](../noise-packets/length-dummy-evidence.json)

The query driver supplies the existing seven eligible input-port caps and the three replication assignments. With E epochs and A attempted clients, let C be A when E is positive and zero otherwise. The finite specialization uses `n_C=max(1,E)`, `n_S=max(1,C)` and `n_M=1`. Each of four client-port counts is bounded by C and each of three responder-port counts by E, optionally tightened by the public command cap. These per-port upper bounds apply to the checked scheduler. A different traffic generator must establish that it obeys them. [Driver resource assignments](../noise-packets/query_resources.py) · [Application call budgets](../noise-packets/application_call_budget.md)

## Using a cost assumption

Run the commands from the repository root.

```sh
python3 -B proof/packet-authentication-cost/cost.py template \
  --query initiator_receives --epochs 2 --attempts 3 --commands 7 > /tmp/receive-cost.json
python3 -B proof/packet-authentication-cost/cost.py evaluate /tmp/receive-cost.json --weight 1000
```

Fill the template before evaluating it. Each of `P_encctxt`, `Pprf`, `P_hash`, `Pcoll1rand`, `Pcoll2rand` and `pPRF_ODH` takes an exact nonnegative rational upper bound and its stated `basis`. The bound must hold uniformly for every listed invocation of that family over all admissible integer port counts, the adversary time and every displayed size. Signed costs inside a primitive cannot automatically be maximized by substituting each port cap. A concrete estimate needs applicable primitive security bounds, size and runtime evidence. The hash output cardinality takes a positive integer lower bound and its basis. Free-text provenance records the supplied justification and cannot verify its truth.

The importable API is `template(query, epochs, attempts, commands=None)`, `risk_upper(document)` and `evaluate(document, weight)`. The first returns an unfilled document, the second returns the uncapped Python `Fraction` N/D, and the last returns N, D, the experiment weight, per-family contributions and both domain and assumption digests. Supplying a different direction, resource budget, primitive argument or runtime definition inside an existing domain fails the identity check. Separate queries may use different justified cost inputs. [Calculator](cost.py)

For one positive integer total weight W and corresponding integer failure mass F, the CryptoVerif premise on that *same unconditioned law* gives F/W ≤ N/D. The largest permitted F is **min(W, floor(W × N / D))**. The Verus theorem transports the bound from a covered exact assignment to the stated upper caps and proves this floor is sharp as an integer constraint. On a common law it also proves that the mass of either directional failure plus the mass of both equals the sum of their masses. Applying this union bound requires the two failure estimates to hold on that law. [Integer and weighted-event proofs](tickets.rs)

## Replay

```sh
source scripts/env.sh
python3 -B proof/packet-authentication-cost/check.py > /tmp/packet-auth-cost.json
cmp /tmp/packet-auth-cost.json proof/packet-authentication-cost/evidence.json
```

The checker uses the pinned CV binary and library, Verus and Z3. It tests borrowed secrecy or opposite-direction bounds, modified typed events and protocol guards, omitted probability terms and a removed failure-law premise. Synthetic fractions exercise flooring and clipping. No primitive strength estimate or measured deployment failure probability is supplied by this article.
