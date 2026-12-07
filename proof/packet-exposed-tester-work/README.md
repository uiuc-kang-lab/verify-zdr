# The four encryption-exposed ChaCha testers

The one-encryption integrity reduction uses the same keyed full-block function for authentication and encryption. This article derives the wrapper work that must be added to each original signed CryptoVerif time argument. The block-function advantage still depends on that time and its leaf's query cap. All numerical counts below use the repository's declared metered example and the checked public size guard. A different deployment needs its own workload and timings.

| Signed leaf | Time argument | Weight | Decryption cap | Block-zero calls | Payload blocks | MAC blocks | XOR bytes |
|---|---|---:|---:|---:|---:|---:|---:|
| 19, request | time_17 | 4 | 1 | 2 | 257 | 2,054 | 16,401 |
| 21, response | time_19 | 4 | 1 | 2 | 961 | 7,684 | 61,450 |
| 22, handshake | time_20 | 4 | 1 | 2 | 0 | 6 | 0 |
| 30, handshake | time_28 | 6 | 3 | 4 | 0 | 12 | 0 |

Applying the signed coefficients gives upper counts of 48 block-zero calls, 4,872 payload blocks, 39,048 Poly1305 blocks and 311,404 XOR bytes. The 4,920 weighted oracle calls are distributed among four separately timed single-key games. Their query ceilings are 259, 963, 2 and 4, respectively. The four advantages enter the predecessor's sum with coefficients 4, 4, 4 and 6.

## Verification

The strict Verus crate stages the original application transport's numerical ChaCha20-Poly1305 definition and the original stopped comparison from packet-exposed-integrity. A single table maps a 96-bit nonce and 32-bit counter to a full 64-byte answer. The executable adapter fetches counter zero once for the clamped authenticator and pad, then fetches each positive counter once for an encryption, including the final partial block. Its compiled seal entry invokes both operations and proves that its ordered oracle log is exactly the formal Seal event's. It refines the bytewise stream. For the application's original nonce-zero, empty-AD transport, the generated payload and tag reproduce the original numerical seal. General AD goes through the predecessor's RFC 8439 padded input definition. The native provider linkage remains at the level established by the pinned predecessors.

The work proof follows the same policy and public replies, including a replay of the exact (nonce, AD, ciphertext with tag) tuple. The reference policy receives the saved plaintext on replay. A structurally malformed candidate consumes one decryption opportunity. A novel complete candidate authenticates with block zero and compares the full tag, halting on its first success. The success criterion is exactly existence of a valid candidate on the original reference path. Every possible original vote discrepancy satisfies it. The work theorem counts the first-success experiment, even when a policy stops before encryption. It also proves the concatenated ordered oracle-call count for the same path. The executable Python observer exercises these cases independently, while the Rust fixture calls the very adapter compiled during strict verification.

The nine metrics count zero and positive-counter blocks, bytes XORed, Poly1305 blocks including the mandatory length block, authenticated AD/body bytes, full 16-byte tag comparisons, an upper bound on bytes inspected for tuple lookup, ciphertext bytes returned by encryption and plaintext bytes returned on replay. The saved tuple has at most 28 + AD + 2 × plaintext-length logical bytes. The observer supplies an existing length-addressable buffer, so format rejection can inspect its length before reading the body. If a deployment first copies or transports arbitrarily large malformed inputs, that extra cost needs its own bound. Transient allocations and interpreter memory require separate implementation accounting.

For nonnegative work rates the formal upper bound adds the fixed cost, at most q+2 policy turns, one seal fee and q open fees. It adds the priced encryption vector and q times the greater of the priced replay and novel-check vectors. The malformed branch has zero additional byte-vector cost. For example, counting a MAC block and a returned replay byte as one abstract unit each gives an extra 65,292 units for leaf 21. Each decryption takes just one of these branches. The frontier's unit-cost example puts the four original time arguments at 202, 203, 205 and 201. If the wrapper additionally costs one unit per MAC block, with all its other rates zero, their conditional totals are 2,256, 7,887, 211 and 213. These sample prices demonstrate addition to the individual signed arguments. The remaining input rates cover dispatch, malformed-input length inspection, allocations, copies and serialization as needed by the chosen execution model. Block-call rates cover the caller-side oracle interface and any evaluation work charged to the distinguisher by the selected primitive game. A time estimate requires justified upper rates in the same units as the corresponding signed caller time. The CLI keeps a missing caller time unresolved even when wrapper rates are supplied. It leaves the primitive advantages, deployment rates and original unguarded first-refusal probabilities unspecified.

## Replay and calculation

Use the repository's pinned Verus and matching Rust toolchain, Python 3 and the cryptography package. The replay compiles the positive artifact, runs six proof mutations and checks public RFC 8439 §2.8.2, empty and partial stream blocks, and both decryption branches at the maximum source sizes.

```sh
python -B proof/packet-exposed-tester-work/check.py --verus "$ZDR_VERUS"
python -B proof/packet-exposed-tester-work/estimate_work.py proof/packet-resource-frontier/metered-example.json
```

For a sparse checkout, pass `--sources` pointing to the full pinned repository. The estimator's `--mode provider_sized` uses necessary outer size ceilings on successful provider inputs. The provider's internal rounded-stream check can reject earlier. The source-sized result applies to runs admitted by the existing public size guard. For unrestricted policies the two original first-refusal masses remain in the application bound.

To price a test, add `--rates FILE`. Supply the emitted `work_scope_sha256`, a nonempty `unit` and `basis`, and a `rates` object containing every key in `weighted_coordinate_caps`. Use integer or exact rational string upper bounds. The resulting four additional time bounds are distinct. For time units their interpretation is conditional on each quoted rate bounding the work of its operation and the execution platform.
