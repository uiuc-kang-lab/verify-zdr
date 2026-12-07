# Fixed-base X25519 public-key collisions

Let `N = 2^251`, `c = 27742317777372353535851937790883648493`, and let the prime subgroup order be `2N+c`. Every valid 32-byte clamped scalar represents `8(N+i)` for exactly one index `0 ≤ i < N`. The proof gives both conversions, checks the little-endian interpretation against an independent base-256 rank, and relates each selected index back to the actual clamped bytes. [Byte conversions and counting proof](../../tee/boundary/src/public_key_sampling.rs)

The curve premise states that public encodings at the fixed base coincide exactly when the two coefficients `N+i` and `N+j` are congruent up to sign modulo the subgroup order. HOL Light proves this relation for the standard RFC function and its canonical public bytes. The selected native fixed-base provider computes those bytes under its recorded ABI and memory conditions. Under the relation, equality means `i=j` or `i+j=c`. For a fixed index `i≤c`, the encoding has exactly two scalar preimages, `i` and `c−i`. Every index above `c` has a unique encoding. The reflected case contributes `c+1` ordered pairs, all outside the diagonal because `c` is odd. An explicit bijection enumerates the `N+c+1` colliding ordered pairs. Two independent uniform clamped draws therefore have public-key collision probability **`(N+c+1)/N²`**.

Each draw corresponds to a fresh successful key generation. Several connections sharing one configured responder key contribute one draw. For `q ≥ 2` draws, the probability of any repeated public key is at most **`choose(q,2) × (N+c+1)/N²`**. The proof selects a repeated pair of positions in each winning tape and records its pair code and the ranks of the other `q−2` indices. The inverse recovers the entire ordered input. The two-draw case attains the stated bound.

For the production NSM fill, the proof keeps separate coordinates for the discarded hardware bytes and five removed bits per seed. They reconstruct the complete winning device tape for each fixed successful return and overshoot schedule. Converting these finite counts to probabilities requires jointly uniform device bytes conditional on that schedule and prior observer information. The selected service has a native proof of the curve premise. Application to real draws requires deployment entropy evidence and the client's separate RNG law. The claim concerns repeated fixed-base public encodings. [NSM fill law](../entropy-sampling/README.md)

The attestation monitor's `KeyReuse` decision identifies an owning epoch and a
second epoch with the same approved public key. Given an enrollment record that
maps each epoch to the successful draw that supplied its key, the proof derives
two possibilities. Both epochs can point to one draw, which is a provisioning
event. Two distinct draws with the same public key give a collision in the
finite count above. This applies when enrollment skips draws or changes their
order. At a fixed fill schedule, the collision coordinates identify the device
tape even when two histories select different receipts and epoch maps. Deployment
evidence must still establish the enrollment and conditional entropy law.

## Impact on the application distinguishing bound

The adaptive receipt experiment charges the first packet or authorization discrepancy in each weighted run. If its first charge is `KeyReuse`, the proof now splits its weight between repeated enrollment and a collision between distinct draws. A run with ten later receipts still contributes its weight only once. Two runs that share a device tape may have different weights, schedules, receipts, or epoch maps. The proof adds their weights in the device marginal before applying a collision bound. [Weighted source experiment](../../tee/boundary/src/responder_reuse.rs)

Fix the public schedule of `q` successful device fills and its `U` discarded overshoot bytes. If every raw device tape has weight at most `w`, the distinct-draw charge has weight at most `w × 256^U × 32^q × N^(q−2) × choose(q,2) × (N+c+1)` for `q ≥ 2`. For a conditionally uniform device marginal, dividing by total weight gives **`choose(q,2) × (N+c+1)/N²`**. The distinguishing bound retains separate terms for repeated enrollment, packet discrepancies, uncovered keys, signing records that lack provisioning evidence, cryptographic game losses, and unmatched submissions. Applying the result to a deployment requires its actual entropy marginal, epoch-to-draw records and a binding from the approved executable to the qualified fixed-base provider.

A release can expose different successful fill counts and overshoot lengths on different runs. The mixture theorem applies the observer to the concatenation of the actual weighted trials. If the raw device tape is uniform within each public schedule, the distinct-draw contribution is at most **`E[q(q−1)] × (N+c+1)/(2N²)`**, where the expectation weights each schedule by its total trial weight. Schedules with zero or one draw contribute zero. The other loss terms retain their original weights. Conditional uniformity matters because the fill lengths themselves can reveal information about the sampled bytes.

Run `python3 proof/public-key-sampling/check.py` with the repository's pinned Verus toolchain. The checker verifies the boundary crate and requires fifteen mutations to fail their target theorems, including dropping a schedule's weight and forgetting earlier schedules.

The Rust test exercises six opposite-sign index pairs and two distinct-key comparisons through the production Noise public-key method and pinned Snow resolver. Run it with `cargo test --locked --manifest-path tee/Cargo.toml -p confined-tee --test public_key_alias`. [Public-key regression](../../tee/tests/public_key_alias.rs)

The original and framed ARM64 service images also ran the linked Snow setter on 45 clamped scalar indices, including opposite-sign pairs and the largest two valid indices. All 2,025 ordered comparisons per image agreed with the sign quotient. Forty comparisons used distinct scalars with identical public bytes. The harness checked each 32-byte public key against an independent X25519 implementation and checked the object reset after every call. Run `python3 proof/public-key-sampling/check_fixed_base_vectors.py SERVICE.elf` with Clang, LLD and QEMU. A separate universal theorem proves the quotient for two actual provider outputs. [ARM64 execution evidence](native-alias-vectors.json) · [Two-call machine theorem](../../docs/native-edwards-scalar.md#equality-of-two-native-public-outputs)

## RFC 7748 fixed-base equality

For a clamped scalar index `i < N`, the 32-byte scalar encodes `8(N+i)` in little-endian order. HOL Light's standard `rfcx25519` function at base point 9 gives equal public coordinates for indices `i` and `j` exactly when `N+i ≡ N+j (mod L)` or `L` divides `(N+i)+(N+j)`, with `L = 2N+c`. On the prime-order subgroup two nonidentity points share a Montgomery coordinate precisely when they are equal or negatives. The proof also handles raw scalar inputs before clamping. [Numerical proof](rfc7748_quotient.ml)

The byte statement uses the same little-endian `num_of_bytelist` and `bytelist_of_num` definitions used by the native proofs. The field bound makes the 32-byte public-key encoding injective. One concrete witness gives equal public keys at indices 0 and `c`, while indices 0 and 1 give different keys. Applying the mathematical result to the service requires a proof that its fixed-base setter returns this canonical byte encoding. [Byte proof](rfc7748_quotient_bytes.ml)

A fresh HOL Light kernel checked all 20 exports using OCaml bytecode. The native compiler exhausted the available memory on this host. Both builds used the identical expanded proof source. [Checked theorem statements and replay hashes](quotient-evidence.json)

Run the checker with the repository's pinned HOL Light and s2n-bignum toolchain. It records the proof and tool inputs and checks the exact remainder predicate and byte-encoding statement.

```sh
python3 proof/public-key-sampling/check_rfc7748_quotient.py \
  --tools /path/to/pinned-proof-tools --fetch
```

### The candidate’s basepoint ladder

The linked service proof expresses its Montgomery result as `x25519_rfc7748_value`. At basepoint 9, that function equals HOL Light’s numerical RFC 7748 function for every 256-bit input. The proof compares the two field formulas, tracks the pair order through all 255 scalar bits, applies the same clamp, and compares the final conversion to an affine coordinate. It also gives the two residue tests for equality of the resulting 32-byte public values. [Field formulas](rfc7748_ladder_step.ml) · [Scalar prefixes](rfc7748_ladder_prefix.ml) · [Affine result and encoded equality](rfc7748_ladder_result.ml) · [Kernel and mutation evidence](ladder-evidence.json)

Two stock HOL Light runs checked the same 41 closed statements. The freshly initialized bytecode kernel used the normal checker’s selected articles and exact targets. [Replay and source hashes](ladder-evidence.json)

The checker imports the original declarations used in the ARM64 proof and records their source files. The linked fixed-base provider supplies these public bytes under the Noise caller’s recorded memory and ABI conditions. [Native caller theorem](../../docs/native-edwards-scalar.md#noise-provider-call)

```sh
python3 proof/public-key-sampling/check_rfc7748_quotient.py \
  --candidate-ladder --tools /path/to/pinned-tools --output target/rfc7748-ladder
```

## Exact probability for two raw seeds

For two independent uniform 32-byte seeds, the probability that the 32 public bytes at basepoint 9 coincide is **`(N+c+1)/N²`**. The HOL proof counts the ordered pairs directly for the standard RFC 7748 function. There are `N` equal-index pairs and `c+1` additional pairs with indices summing to `c`. These sets are disjoint because `c` is odd. Each index has 32 raw seeds, distinguished by the five discarded bits. The complete collision event therefore contains `(N+c+1) × 32²` raw byte-string pairs out of `2⁵¹²`. The proof includes both round trips between fixed-length byte strings and their little-endian integers. [Counting proof](rfc7748_collision_count.ml)

With both flags below, HOL also checks that the candidate ladder has the same collision event for each pair of input byte strings. The ratio applies to the actual distribution of two device draws when they are independent and uniform. For the selected fixed-base provider the same count holds at its native return. Repeated enrollment, transfer of those output bytes into deployed keys and the device sampling law remain separate obligations. [Native return-byte count](../../docs/native-edwards-scalar.md#exact-probability-for-observed-return-bytes) [Candidate probability](rfc7748_ladder_count.ml) · [Theorem statements, exact counts and negative controls](collision-count-evidence.json)

```sh
python3 proof/public-key-sampling/check_rfc7748_quotient.py \
  --candidate-ladder --collision-count --tools /path/to/pinned-tools \
  --output target/rfc7748-collision-count
```

On hosts with limited compiler memory, add `--bytecode` to either mode. The checker builds the stock HOL Light bytecode library from the pinned sources, compiles the complete selected proof, and starts a fresh kernel. Its receipt records the expanded source, checker and tool hashes, shared OCaml libraries, selected declarations, and every closed theorem. The complete collision-count replay reproduced all 61 closed statements, including all 41 ladder and 20 quotient statements previously checked in separate fresh runs. [Stock bytecode replay record](stock-bytecode-evidence.json)

## Arbitrary peer encodings and key agreement

For every pair of 32-byte inputs, the selected Dalek ladder computes the stock RFC 7748 result, including high-bit aliases, coordinates that reduce modulo the field prime, and inputs that produce zero. If each peer instead supplies the public key derived from its own private input at basepoint 9, both computations produce the same nonzero shared secret. The result also covers equal private inputs. [Kernel statements and source fingerprints](peer-agreement-evidence.json)

The standalone checker loads the quotient, the selected ladder declarations, and the four agreement articles. It reports 46 results. The recorded run checked the five agreement exports on the stock kernel containing the 41 earlier results.

```sh
python3 proof/public-key-sampling/check_peer_agreement.py --tools /path/to/pinned-tools
```

For the public `pow8` table used by the replicated NK responder, the received coordinate now has an explicit three-doubling formula over the complete RFC 7748 input domain. The stock HOL kernel also checks honest-key membership, the quadratic twist, and the shared-output consequence for every clamped scalar. [Public cofactor class and scope](PUBLIC-CLASS.md)
