# Finite private discrepancies from addressed callbacks

At each active, matching joint history, the proof counts the fresh coin blocks on which the next public observations agree and the addressed private delivery lists differ. It uses the existing joint experiment's first-difference predicate and its shared finite round law. A public change on the same block takes precedence. A stop or an earlier discrepancy ends the opportunity for a new charge. [Bound and source comparison](callback_private_loss.rs)

Each selected callback has a receipt from the verified observation board. A missing public return withholds the private reply. A delivered record contributes one entry containing its address and its bytes. Even a record with an empty byte string is a delivery. The construction retains the complete ordered private traffic before and after the selected position on both sides.

Five disjoint classes give the exact private first-hit numerator at a live prefix.

- **Only the left side withholds** when the right receipt has a record and the surrounding traffic matches.
- **Only the right side withholds** under the symmetric conditions.
- **Checkpoint collision** requires unequal qualified records under aligned conditions. Their independently loaded byte strings are distinct and hash to the same accepted digest. The original owned artifact loader provides the hash relation. Identifying the loader's bytes with the bytes passed to each invocation is an explicit obligation.
- **Different qualified deliveries** covers different addressed records outside the aligned conditions. Alignment requires a common registered worker route, true request, model shape, response capacity, and one observed decision word extending the other. Under alignment, equal decoded weights let the existing callback comparator establish identical bytes and callback decisions in either prefix order.
- **Other private deliveries** uses the full ordered private lists when the surrounding traffic differs or the round has no selected receipt. This accounts for unrelated traffic and avoids charging a selected difference that another delivery masks.

When other private traffic matches and jointly qualified calls have aligned inputs and equal decoded weights, a second finite theorem bounds the private numerator using only unilateral missing decisions on equal-public blocks. It compares no response bytes when estimating this timing term.

The checked finite bound carries those local counts through the existing recurrence for a fixed setup and any finite horizon. If each round uses **w** fair bits, each fresh block at a matched prefix has probability **1 / 2ʷ**. The result supplies the private component of an existing application budget. The public component and game advantage are separate inputs. [Causal recurrence](causal_round_loss.md)

An independent enumerator compares complete histories with the guarded recurrence on 4,096 three-round tapes. It exercises two missing replies, one-sided withholding, a later stop, simultaneous public and private changes, two kinds of qualified disagreement, a synthetic hash collision, and an unrelated delivery that masks a missing selected record. A second 4,096-tape run uses common inputs and matching surrounding traffic. Counting unilateral withholding gives 1,548, the same numerator found by full private-history comparison. The synthetic digest in the first experiment supplies a reachable fixture case. The theorem assigns no numerical collision probability. [Example](callback_private_loss_vectors.py)

Applying the bound to a deployment requires identifying each selected slot with its successful or withheld source callback, identifying the observation board registration and public timing, and supplying the coupled next-block law. The proof makes these conditions explicit for ordinary event sources and abstract joint worlds.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_callback_private_loss.py
```
