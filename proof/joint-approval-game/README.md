# Single-game ceiling for one stock offer approval

Fix one public pre-submit test. An environment starts an honest client attempt, uses its ordinary one-bit approval outcome, and stops before a private request. A missing return or a refusal contributes zero. For a stated class of public offer generators, this article bounds all their votes using one signing-game population. A separately evidenced real approval floor above that ceiling plus the proposed epsilon separates this particular public test for every candidate in the class. The signed reference release identity selects the same trusted client, policy, service, model, EIF and PCRs as the fixed-route article in each profile. [V1 experiment](../../assurance/security-experiment.md) · [Reference identities](../fixed-route-approval-frontier/evidence.json)

## Actual inputs and queries

The executable reduction takes one classical public generator, one prior public byte string, two honest verifier instances and two challenge/tape pairs. It captures the real journal’s prior report-tagged Sign messages before calling the generator. Each generator call receives only the same prior, its own challenge and its own tape. A returned offer is passed unmodified to the original stock offer test. Stops, rejections, the two orders of completion status, duplicate signed messages, different leaf certificates and unequal signature bytes are allowed. The signature inventory requires no recorded nonce preimages. It remains private reduction bookkeeping. [Generator and reduction](joint_source.rs) · [Inventory capture](inventory.rs) · [Original stock check and extraction](../single-challenge-fork/fork_source.rs)

After both decisions, the reduction submits the original Verify tuple for every approval to one journal in left, right order. When the same full signed statement approved different nonces, it also submits the two distinct 161-byte source binding inputs to Compare. These operations add up to two Verify and one Compare and add zero Leaf or Sign calls. No game answer goes back into either generator continuation. The first approval outside the inventory triggers the original game loss if its reached verification agrees under an enrolled key. A charged in-inventory pair triggers that same game loss when its reached digest values agree. The first case is measured on the left draw. The common conditional marginal makes that sufficient. These two charged sets are disjoint. An absent game match, incomplete signing inventory, unenrolled leaf, differing reached verifier verdict or differing reached digest incurs the explicitly defined exception on the affected event. The constructed recorded journal establishes inventory completeness relative to its own prior calls. Authenticating the prior calls and signer enrollment belongs to the game embedding. [Chronological charge](joint_charge.rs) · [Signing game](../binding-monitor/monitor.cv)

## Finite bound

A prechallenge history may include arbitrary prior adaptive public interactions and correlated advice, frozen before the fresh draw. Let W be its total number of prior weight units and D the common conditional one-draw denominator after finite rational refinement. Pair weight in a history is its prior weight times its two continuation weights. The honest one-attempt observation has denominator WD, and the reduction has denominator WD². Let M bound prior inventory length, C bound the credited weight of any nonce conditional on each positive prefix, U count approvals outside the inventory in one-draw units, and F count different-nonce pairs landing on the same inventory slot in pair units. L bounds the union of complete-game loss and priced source discrepancies in paired units. The proof gives both

```text
D U + F <= L
G² <= W M (C G + F)
```

Here G counts covered approvals. The total public vote is U+G. For any proposed integer upper bound J, put K = WM, T = J+1 and I = floor(L/D). The minimum over integer u from 0 to I of

```text
(T-u)² - K C (T-u) - K (L-Du)
```

must be positive, and J must be at least I. The quadratic’s discrete minimum has a two-neighbor certificate, so the calculator finds a checkable cap without enumerating 256-bit tickets. The theorem certifies the resulting numerator. The calculator additionally compares its answer with independently enumerated small populations. Unequal real and candidate denominators are compared by exact cross multiplication. [Disjoint accounting](joint_ceiling.rs) · [Checked certificate and class quantifier](certificate.rs) · [Integer calculator](bounds.py)

For a hypothetical W=1, D=100, M=4, C=1 and L=300, J=36 gives an approval ceiling of 9/25. Giving both reductions the whole budget separately would allow 39 votes. A hypothetical real floor of 1/2 yields a public gap of at least 7/50. With zero game losses and zero unmatched mass, eight prior slots and a fresh uniform 256-bit draw give at most 8/2²⁵⁶. These numbers illustrate the arithmetic only.

## Conditions for applying this to V1

* The fixed observer must fit the V1 budget, including the honest stock policy and clock, transfer and stop behavior. Its indicator must be a lawful observable in the chosen real and ideal populations. The full measured policy and verdict must be faithfully represented by the stock test. The real approval floor is external.
* The class must have an efficient two-continuation realization from the same prechallenge state. This includes the signed prior history, challenge distribution conditional on that history, independent fresh continuations, public timing and budget enforcement. The Rust generator argument list expresses the data flow. Rust alone cannot establish an arbitrary implementation's lack of ambient mutable state or hidden resources. No protected epoch is restored or cloned. Fresh independent software copies and prior advice that can actually be generated by the reduction require justification.
* All relevant public and attacker-owned client interactions and previously acquired advice must fit the matched prior experiment. In the no-postchallenge-issuer interpretation, the generated suffix has only Verify and Compare calls. A legitimately available later signing or a response from a separately furnished measured ongoing responder is outside this reduction unless an independent embedding explains it. V1's verification budget counts verifications. Host control of scheduling and byte forwarding does not by itself provide a postchallenge signing operation. Reproducing the first approval alone would also leave the continuing same-key responder obligation. [V1 parties, interface and leakage](../../assurance/security-experiment.md) · [Original one-address route](../fixed-route-issued-service/README.md)
* The CryptoVerif 2.13 monitor checks one union event. To instantiate L, exhibit the whole paired reduction as an admissible game adversary and price the actual sign, key-collision and hash advantages, including keyed-hash and native primitive correspondence. Count all preparation, path verification, hashing, message lengths, setup generation and prior oracle use. The reduction may need two additional checks for the same enrolled leaf and one additional comparison. Its resource budget differs from that of the single V1 test. The finite proof does not sample the physical game, provide a production price, or establish that every permitted V1 simulator lacks an issuer. [Game query and symbolic time bounds](../approval-statement-reuse/evidence.json) · [Predecessor two-law proof](../single-challenge-fork/README.md)

## Replay

From a complete checkout with the pinned compiler, Verus and Rust environment:

```sh
python3 -B proof/joint-approval-game/check.py --verus "$ZDR_VERUS" --rustc "$(rustup which rustc)" --check
```

Use TMPDIR for the compiled stage and local fixtures. Replay verifies the complete stock proof crate without cheating flags or partial module selection on the positive run. The negative checks each require a logical failure at the named function. The ordinary fixture parses a historical public AWS document to test the captured inventory and runs nine stopped/refused pairs, including both generator arms. It sends no network traffic and produces no newly accepted attestation.
