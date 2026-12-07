# Response header loss in a reachable round

Fix the setup, arm and raw coin prefix. Both executions have matched through that prefix, and the environment has issued its next command. The responder chooses a suffix of the four-byte public response length from a reference profile. Its policy takes the public host history, the environment's current public signal and the host command. Use one policy across prefixes that share this public information. The executable commitment takes the public profile before the accepted byte count is available. It succeeds for a supported cap, a header prefix of fewer than four bytes admitting a permitted suffix, and a profile whose ticket sum fits in 64 bits. [Causal round budgets](causal_round_loss.md) · [Public header profile](header_deadline_mass.rs) · [Joined proof](header_round_loss.rs)

The verifier computes both next observations using the original coupled coin samplers, the reached states, the host and the environment. On a classified block the two transfers must have the same public owner, the same prior accepted prefix and the same positive acknowledged length ending within the four-byte header. Each observed chunk must be the exact slice of its ordinary response writer. The peer's pending header suffix must equal the committed offer. Feedback may differ. On every other block the theorem keeps both full observations. The executable `acknowledged` function calls the ordinary positive-transfer operation on both cursors, returns the committed owner and exact chunks and proves that each writer appended the corresponding bytes to its own prefix. [Ordinary frame cursor](../noise-packets/application_frame.rs) · [Join](header_round_loss.rs)

Let **T** be the mass of classified blocks, **S** the total weight of their observed chunks matched by the offer, and **R** the mass of other first public differences. The latter includes differing feedback on an otherwise matching header and any public difference on an unclassified block. The `profile_budget` theorem proves

```text
public first-hit numerator + S = T + R
private first-hit numerator = mass of equal-public blocks with unequal addressed private replies
conditional denominator = 2^bits_per_round
```

The reference profile has one row per classified next block in fair enumeration order. Its tickets must equal that block's weight and its chunk must equal the source writer's acknowledged slice. This alignment is a per-prefix obligation. Fitting a profile to an aggregate of several hidden prefixes alone does not establish it. The committed suffix maximizes **S** over permitted suffixes. A block with both a public difference and a private difference contributes only to the public term. When unclassified public events agree and matching headers carry identical feedback, `aligned_feedback` proves that the exact public numerator is **T − S**. These numerators supply local obligations to the existing application bound. [Conditional application theorem](causal_round_loss.rs)

The proof also constructs a two-command scheduler. It reaches the matching addressed prefix on its first command, branches on the fresh fair block on the second command, and then stops. The admitted cursor pairs, reference rows, fallback events, feedback and private recipients are explicit inputs. A Rust fixture runs two ordinary writers from their initial states to that public cut. Among eight continuations, six perform the classified write. Four one-byte source transfers match the chosen suffix and two two-byte transfers miss. Different feedback and a different public owner add one public difference each. Two other blocks have private-only recipient differences. The fixture obtains public mass **4/8** and private mass **2/8**. These counts apply to the constructed finite experiment. A deployment bound still needs its own event alignment, conditional profile, remaining public and private costs, and cryptographic term. [Executable fixture](header_round_loss_vectors.rs) · [Evidence](header_round_loss_evidence.json)

Replay from the repository root with the pinned toolchain. The checker uses one verifier thread.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_header_round_loss.py > /tmp/header-round-loss.json
cmp /tmp/header-round-loss.json proof/ideal-attestation/header_round_loss_evidence.json
```
