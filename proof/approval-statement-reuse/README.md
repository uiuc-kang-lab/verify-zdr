# How many fresh approvals can previously signed statements explain?

An environment runs the ordinary verifier on a bounded number of its own client attempts. At a finite stop before application submission it outputs one bit indicating whether more than a public threshold of distinct challenges received approval. The client can reject, accept the same challenge repeatedly, and stop after any completed local test. The observer needs only its own challenges and success bits. The reduction additionally processes the public offered bytes. Its registry and game submissions are internal and do not enlarge the environment's observation. [Experiment v1](../../assurance/security-experiment.md) · [Original observer](../distinct-approval-quota/observer.rs)

## Extracting the signed bytes

On success, `Probe::observe` records the real result of `setup::test_offer`, which calls the original `client::approve` under the supplied policy. This includes certificate/COSE/CBOR checks, challenge and deployment binding, and successful initiator setup. The wrapper extends only the tester's erased postcondition to retain an already established source invariant. The extractor reparses the public offer and derives the original certified SEC1 point, signed COSE Sig_structure and 96-byte signature. It uses the production code for the deployment hash and the exact 161-byte binding input. No new clock read, certificate validation, signing key, or issuer capability is required. [Capture](extraction.rs) · [Auditor](probe.rs) · [Original tester](../ideal-attestation/setup.rs)

For any two approvals, equality of the signed raw message implies equality of the parsed report binding. This follows from injectivity of the fixed-header Sig_structure in its payload and determinacy of the original parsed claims. Keys and signature encodings can differ. If their public nonces differ, octets 65 through 96 of their binding inputs differ. A shared binding digest then gives an explicit pair of distinct 161-byte public inputs. This argument does not require equal deployments, uniquely issued epochs, unpredictable challenges, or a provisioning log associating every signature with an epoch. [Statement and input lemmas](extraction.rs)

The reduction submits one Verify query per completed approval at its actual ordinal. On detecting the first equal-digest, unequal-challenge pair it submits both original inputs to Compare. Rejects submit nothing and the entire run submits at most one Compare. Port calls neither return an answer to the application nor authorize issuance. The concrete Journal copies the bytes in order. External Leaf and Sign occurrences must come from a faithful enrollment/signing history, including any preexisting signed archive accessible to this run. Additional calls between observed attempts must preserve the prior prefix. Bounds on work include the ordinary approvals, two additional hashes and bounded public parsing on success, copying bytes, and at most K(K−1)/2 scans of earlier successful reports for K approvals. Actual challenger access, encodings, primitive runtimes and game time ceilings must support this composition. [Chronological probe](probe.rs) · [Original loss event](../../tee/boundary/src/binding_game.rs)

## One event for the whole budget

Let Q bound the number of distinct raw signed inputs with the 18-byte protected ES384 Signature1/empty-AAD prefix across the **entire** common signing history. A prior certificate's DER TBSCertificate has a different first byte. Other inputs with this prefix conservatively count even if malformed or under a different key. Let S bound the number of distinct approved challenges for which the exact reached key was unenrolled or the corresponding primitive Verify disagreed with the successful application. Both counts use the same run. At an actual Verify, only a prior Sign of that exact key and message prevents the unsigned-message loss. A later signing cannot repair that occurrence.

On a run where Compare agrees with the reached source SHA-256 and no shared loss occurs, the number of distinct approved challenges is at most the number of distinct report-tagged signed messages plus the uncovered distinct nonce count. To see why, choose a nonce representative for each signed raw message. An aligned successful approval with no loss has an earlier matching signing. Every successful occurrence of that same raw message has the same nonce, since two different nonces would have triggered Compare. The resulting image has at most the cardinality of the signed-message set. This counts reuse across all covered keys and avoids a separate cryptographic loss charge per attempt. [Checked cardinality and probability](advantage.rs)

Let A and B be the probabilities of the public test passing at threshold Q+S in the real and candidate-ideal trajectory laws, U the **union** probability of either quota excess or reached comparison disagreement, and p a valid upper bound for the one shared game loss. The checked integer inequality is equivalent to `|A−B| ≥ A−U−p`. The two finite laws may have different positive total weights. If R and I are those totals, a and b are their respective hit weights, u the ideal residual weight, and p = n/d with d positive, the article establishes

```text
|a I − b R| d + u R d + n R I ≥ a I d .
```

Here U excludes the game loss itself. Overlap between quota excess and hash mismatch is counted once. The simpler `threshold_gap` version uses the union of **all** residual and game events and therefore also avoids charging overlapping events twice. Both laws must separately represent the same chosen environment, public policy, budget, stop, coins and real/ideal client test definitions. The pathwise result accepts arbitrary finite cutoffs; it assumes all counted source tests complete normally and their result agrees with the recorded observation.

The checker replays the unchanged CryptoVerif 2.13 query `event(loss) ==> false` and all four symbolic time definitions. Its upper expression is

```text
Psha384(time_4) + Psha384(time_3) + Nleaf * Psign(time_2, Nissue)
+ 2 * Nleaf^2 * Pkeycoll + Psha256(time_1).
```

Using this expression for p requires a reduction realizing the chronological *whole-run* loss marginal within the game's `Nleaf`, per-leaf `Nissue` and `Ncheck`, total `Npair`, message-size and runtime budgets. These include unrelated work under the enrolled keys. Unenrolled dummy queries may be omitted by a projection only if it preserves loss. Independently generated signing keys, hash-family setup, fixed implementation/abstract oracle agreement and the actual prior signing history are separate obligations. An enrollment record alone cannot demonstrate possession or registration of a deployed Nitro private key. The source extractor uses the original public SEC1 encoding; a normalized-key registry must establish identity and reached verifier agreement. The checked game does not supply a concrete numerical probability for fixed production SHA or the selected deployment. The result grants no online issuer to v1. [Game](../binding-monitor/monitor.cv) · [Canonical key interface](../signing-key-identity/README.md)

## Replay

```sh
source scripts/env.sh
python3 -B proof/approval-statement-reuse/check.py --check
```

A sparse article checkout can use `--root` for the full root. Use an executable temporary filesystem with `TMPDIR`. The checker compiles the entire original boundary with the strengthened tester, verbatim observer and three modules using pinned Verus and one worker. It checks semantic mutations at their intended proof locations. A host fixture extracts the original historical certificate interval with the verified DER method, rebuilds its signed message from the original COSE envelope and checks the message, signature and canonical key commitments against the previously measured signing callback. The fixture also checks emitted raw Journal bytes and 5,120 synthetic comparison prefixes. Those prefixes exercise equality logic only. The public document is historical; this run measures no approval of a selected release or native ARM64 client and evaluates no production chance of acceptance. [Checker](check.py) · [Host fixture](vectors.rs)
