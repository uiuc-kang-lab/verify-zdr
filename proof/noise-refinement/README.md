# Production NK source refinement

The production channel now executes the verified fixed-profile NK engine in
[`noise_nk.rs`](../../tee/boundary/src/noise_nk.rs). Snow supplies only its pinned
X25519, SHA-256 and ChaCha20-Poly1305 primitive implementations through the narrow
[`noise.rs`](../../tee/src/noise.rs) adapter. The production path no longer calls
Snow's handshake, HKDF or transport state machine.

Run the actual source proof and semantic regressions offline:

```sh
source scripts/env.sh
python3 proof/noise-refinement/check.py
python3 proof/noise/check.py
```

The first command verifies unchanged copies of the eight selected modules and their production root helpers. It attaches `#[cfg(any())]` to each unrelated module declaration so existing attributes still apply to the original item. It then requires 39 core/model mutations to fail proof obligations. Parser
errors, unsupported constructs, timeouts and solver limits are failures of the
check, not successful mutation detection. Logs are in `target/noise-refinement/`.
The computational check independently verifies the models and preserves their
exact probability bounds; it also runs differential native execution tests.

## Checked production behavior

The core proves, over explicit individual primitive operations:

- HMAC's 64-byte inner/outer pads and SHA input bytes; HKDF Extract and the exact
  `0x01` and `first || 0x02` expansion inputs. Temporary pad/expansion arrays are
  passed to the specified wipe operation after use.
- The exact 32-byte protocol name, unchanged initial chaining key, and prologue
  and responder-key transcript mixing.
- The `e, es` and `e, ee` wire schedules: 32 public bytes followed by 16 tag bytes,
  nonce zero, transcript hash as AD and empty handshake plaintext. Every DH
  output must contain a nonzero byte before it enters HKDF.
- Necessary **and sufficient** acceptance/emission conditions for the raw
  packet operations, including rejection of every non-48-byte packet. A
  reject-everything mutation fails these conditions.
- Correct directional Split keys and typed initiator/responder transitions.
  The implementation of the shared `handshake::Crypto` trait is itself checked;
  there is no native state-machine dispatcher hidden behind that contract.
- Actual AEAD outputs supply `composition::Transport::incoming/outgoing`.
  Each direction is consumed before its operation, at nonce zero. A failed or
  repeated operation poisons the channel. Every returned decryption failure
  clears the entire supplied plaintext buffer. Failed/invalid handshake calls
  consume the handshake capability.

No target theorem adds `assume`, `external_body`, `admit` or a generic secure
channel contract. The native primitive contracts are separate explicit premises:
SHA output, X25519 public/DH output or failure, AEAD encryption/decryption bytes,
random seed generation, immutable secret-handle views, and zeroization. Their
functional/arithmetic implementation proofs are not supplied by this source
proof. Resolver metadata checks are defensive checks, not proof of resolver
honesty. Allocation failure, aborts, residual registers, compiler copies and
physical erasure are outside the returned-error wipe theorem.

The native adapter owns keys in `Zeroizing<[u8;32]>`, wipes scratch DH and cipher
key slots after each call, and uses the existing audited primitive destructors.
That is concrete cleanup code, not a new whole-machine erasure theorem.

The separate [candidate backend and bridge](../crypto-reuse/README.md) adds
checked buffer-capacity, exact-copy, preserved-tail and wipe-call obligations
under native AEAD/wipe contracts. Its compatibility tests exercise this NK core,
but the candidate is not selected by the production adapter above and ordinary
Rust native adapter bodies are not Verus-checked. Completed upstream
ChaCha20-Poly1305 and ARM64 X25519 replays cover their pinned candidate artifacts;
SHA-2 replay remains resource-incomplete. None of these results establishes
current production linkage, the computational instantiation or whole-machine
erasure.

## Framing and model-expression bridge

[`noise_encoding.rs`](../../tee/boundary/src/noise_encoding.rs) proves:

1. The exact 32/16-byte packet encoding is injective and both slices round-trip.
2. A 32-byte transcript prefix concatenated with arbitrary public input has an
   unambiguous split. This is encoding injectivity, not hash injectivity.
3. An independently spelled Extract/Expand expression equals the checked HKDF
   specification, down to both hash pads and counter bytes.
4. The checked write/read relations refine independent `prepare`/`process`
   expressions for DH, transcript, HKDF, AEAD and resulting state.
5. The production adapter explicitly clamps X25519 seeds in checked code. Both
   round trips of `(clamped seed, five discarded bits)` are proved, as is
   clamping idempotence. The inverse indexes are exactly `0..32`, establishing
   32 preimages per clamped seed and the equal-preimage fact needed for uniform
   raw entropy to induce the abstract clamped distribution. The CryptoVerif
   library documents precisely this bijection in `DH_clamp`. This does not
   prove the elliptic-curve ladder or the native entropy distribution.
6. Split commutes with updates to the transcript hash because it depends only on
   the chaining key. No collision-freedom assumption is used for this equality.

These are universal local byte/algebra proofs, not fixture comparisons. The
operation expressions correspond to the operations written in the checked
CryptoVerif model, but there is no verified parser/translation from CryptoVerif
syntax/semantics to these Verus expressions. That cross-language interpretation
is still reviewed rather than mechanically proved.

## Computational result and remaining bridge

`../noise/NK-contexts.cv` now models up to `n_C` independently generated responder
static keys/public contexts, each with up to `n_S` sessions. Every context is
chosen publicly by the attacker after its static public key is disclosed. Hash
family key and challenge bit are shared across contexts. Context-local nonce
budgets, zero-DH rejection, and authentication events containing both the static
public key and exact prologue are explicit. CryptoVerif proves challenge-bit
secrecy and both injective application-message correspondences, with all
cross-context terms retained in the reported bounds. Compromise is excluded in
this model, matching the production threat model; the separate original model
retains its single-context corruption result.

For the pinned exploratory ARM64 ELF, the HOL Light theorem
`CANDIDATE_DALEK_CLAMP_CALL` follows the linked `mul_clamped` wrapper from
entry to its branch into Montgomery multiplication. For every raw 256-bit
seed, the scalar passed on the stack has bits 0–2 and 255 cleared, bit 254
set and all remaining bits preserved. `CANDIDATE_DALEK_CLAMP_32_TO_1`
proves that the scalar in the actual argument slot has exactly 32 raw-seed
preimages. The proof reconstructs each seed from the result and its five
discarded bits. Uniform raw seeds therefore produce uniformly distributed
clamped scalars. The native entropy source remains an assumption.
[Scalar proof](../../experiments/static-sha256/dalek_scalar.ml) ·
[Preimage proof](../../experiments/static-sha256/dalek_seed_distribution.ml)

The HOL Light theorem
`CANDIDATE_DALEK_PEER_DECODE` covers the first 35 instructions of the linked
Dalek Montgomery multiplication. For every 32-byte peer input, the theorem
identifies each of the five 51-bit limbs written to the stack.
`CANDIDATE_DALEK_PEER_RED` proves their radix sum is the little-endian input
modulo $2^{255}$ and that its residue modulo $2^{255}-19$ equals the formula
for `red(X)` in the CryptoVerif curve25519 model. This includes inputs whose
top bit is set and noncanonical values from $p$ through $p+18$. The theorem
ends before the Montgomery ladder. `CANDIDATE_DALEK_INPUTS` composes both
routines and proves the peer residue and complete clamped scalar are present
together at that point. [Peer proof](../../experiments/static-sha256/dalek_peer.ml) ·
[Candidate replay](../../experiments/static-sha256/README.md)

Open obligations include proving the linked ladder and canonical output
encoding, connecting these machine contracts and the clamping bijection to the
computational group's interface, justifying fixed SHA-256 as an instance of the
public keyed hash-family model, binding primitives and adapters to the release,
and composing the observations of the complete service.

The native differential tests compare 256 deterministic fixtures against an
independent byte-schedule implementation and Snow, and separately exercise
low-order peers, malformed packets, failed authentication, poison propagation
and complete destination clearing. Shared primitive implementations and finite
fixtures do not prove those remaining primitive/typed-domain obligations.
