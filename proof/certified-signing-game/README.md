# Delegated certificate and report signing

For one honest root, an enrolled intermediate CA and an enrolled leaf, CryptoVerif proves that accepting two certificates and a report implies three prior events. The root authorized the exact first `TBSCertificate` for the intermediate key. That intermediate authorized the exact second `TBSCertificate` for the leaf key. That leaf signed the exact report input. Root, intermediate and leaf use the same signature algorithm and public hash. The verifier obtains both child keys by applying `subject` to the authenticated bytes. The adversary supplies all three byte strings, all three signatures and the schedule. The correspondence permits repeated acceptance of an earlier issuance. [Game](delegation.cv) · [Shared verification predicate](pki.cvl) · [Evidence](evidence.json)

| Enrollment policy | Proven origin of an accepted path |
| --- | --- |
| Closed | Both authorized enrollment events and the leaf’s report event. |
| External grants allowed | Either the root authorized the first exact TBS via its external policy, or the root enrolled the intermediate and that intermediate authorized the second exact TBS via its external policy, or both enrolled edges and the report were issued. |

An external grant explicitly authorizes the subject of the bytes that the issuer signs. Its holder may use its own signing key according to its own policy. A grant identifies an authorized path out of monitored issuance. It does not establish whether the external holder also appears in the enrolled population. The open game places no equation on the issuer’s external-policy predicate. The closed game uses the same process and specializes this predicate to false. Neither theorem restricts certificate metadata or report bytes to a canonical encoding. The linker to a real parser must recover the same verification key from the same original TBS. [Closed query](closed.cv) · [External-grant query](external.cv)

## Bounds and longer paths

The two-edge games support `Nca` independently generated intermediates and up to `Nleaf` independently generated leaves per intermediate. Certificate requests, report requests and verification requests can interleave. Enrollment is a public key-generation action. Signing a certificate under the closed policy requires its actual subject to equal that enrolled key. The adversary chooses each TBS and can obtain multiple certificates for an enrolled subject. The root and intermediates have different signing-query limits. Leaf report signing accepts arbitrary raw inputs, including earlier inputs.

The receipt contains the exact CryptoVerif bounds and all nine reduction times for each policy. Each bound includes one UF-CMA term for each signer role, six public hash collision terms, and a key-collision term. For example, the intermediate term is `Nca * Psign(time_4, Nleaf * Ncaissue)` under closed enrollment. Allowing external leaf grants changes the query budget to `Nleaf * Ncaissue + Nexternalleaf`. `#leaf` and `#certify_ca` are CryptoVerif’s channel query-count bounds. [Complete bounds and time definitions](evidence.json)

A separate game supplies one shared verification operation for an arbitrary sequence of certificate or report checks. The caller supplies the claimed public key, original bytes and signature. The returned boolean is the verification outcome. After each successful verification under a currently monitored key, the game tests for an exact prior `(key,bytes)` entry in the global signing history. The probability that any such check lacks its entry is at most

```text
Psha384(time_3) + Psha384(time_2) + Nkey * Psign(time_1, Nissue) + 4 * Nkey^2 * Pkeycoll
```

`Nverify` bounds all verification submissions in that experiment and occurs in the reduction runtimes. A caller can submit the 2–17 accepted certificate/report checks identified in the application source. The archive has four certificate edges followed by one report check. Applying this bound to those calls requires an online adapter that submits each original message, signature and normalized verifying key, respects the total budgets, and has enrolled the monitored signer by then. Every honest signing must appear at its issuing step in the same history. Hierarchical authorization along longer chains requires a separate path argument. [Registry game](registry.cv) · [Application and archive calls](../client-certificate-links/README.md)

## Nonvacuity, assumptions and replay

A straight-line witness runs the same enrollment predicates, signing operation and path verifier on arbitrary CA metadata, leaf metadata and report bytes. It constructs TBS inputs whose subjects are the generated child keys, signs both and the report, and checks the same three signatures twice. All three decisions, including replay, simplify to true. The failure event has probability zero. Only this witness assumes a template for constructing eligible subject bytes. In the hierarchical games a matching public schedule uses one root, one intermediate, one leaf, one issue query to each and two verify queries. Eight controls lose the designated proofs when local model edits change enrollment, external grant attribution, recorded bytes, the parent verification key or replay. [Witness](replay.cv) · [Controls](check.py)

Computational assumptions are the pinned library’s probabilistic UF-CMA signature family, its independent public-key generation and public-key collision bound, and its public keyed collision-resistant hash family. A concrete instantiation requires appropriate ES384 key generation and confinement, the SHA-384 family-to-fixed-function assumption, the trust anchor, real issuer authorization and a faithful issuance log. Certificate profile, lifetime and hardware claims remain application obligations. This directory supplies formal games for the designated calls. It performs no archive or platform attestation.

Run with the pinned Linux CryptoVerif 2.13 executable and `default.cvl` in `.tools/formal/cryptoverif2.13`, or pass their paths using `--cryptoverif` and `--library`.

```sh
python3 -B proof/certified-signing-game/check.py > /tmp/certified-signing-game.json
cmp /tmp/certified-signing-game.json proof/certified-signing-game/evidence.json
```
