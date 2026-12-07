# RustCrypto primitive compatibility pilot

This independent crate exercises the **source/API integration** of the SHA-256
and ChaCha20-Poly1305 releases in Intrinsic's published proofs. It does not
replace the production primitives or assert that a theorem covers this crate's
machine code. Its own lockfile leaves the inference and TEE lockfiles intact.

The [2026-11-27 historical replay summary](../../../assurance/evidence/crypto-reuse-2026-11-27.json)
records a completed four-theorem ChaCha20-Poly1305 upstream replay. SHA-2 replay
remains resource-incomplete. Neither result proves the pilot's native Rust
methods against the bridge contracts or authorizes replacing production crypto.

The reference is [`rustcrypto-fv` at
`8aa4609b671d14e960a83ad790b0373b8cac14a4`](https://github.com/intrinsic-technologies/rustcrypto-fv/tree/8aa4609b671d14e960a83ad790b0373b8cac14a4):

| Pilot | Published wrapper API | Candidate configuration |
| --- | --- | --- |
| `hash_slices` | `Sha2/program/src/lib.rs`: `sha256_digest_slices`, `Digest::new` / `update` / `finalize` | `sha2 = 0.11.1`, `oid`, software backend; no `alloc` or `zeroize` |
| `seal_in_place` | `ChaCha20Poly1305/program/src/lib.rs`: `chacha20poly1305_encrypt_in_place`, `AeadInOut::encrypt_in_place` | `chacha20poly1305 = 0.11.0`, `alloc`, software ChaCha20 and Poly1305 backends |
| `open_in_place` | same file: `chacha20poly1305_decrypt_in_place`, `AeadInOut::decrypt_in_place` | same configuration |

`upstream-packages.json` records the union of registry package versions and
checksums in those two published lockfiles. The runner rejects missing or
changed pins. `Cargo.lock` also contains the old, patched production dependency
graph used as the differential reference.

Run from the repository root:

```sh
bash proof/crypto-reuse/adapter/check.sh
# After fetching dependencies once, this also supports --offline:
bash proof/crypto-reuse/adapter/check.sh --offline
```

The runner requires Python 3.11 or newer for `tomllib`, selects the repository
Rust toolchain, pins software-backend flags,
and uses this directory as the Cargo root. Calling `cargo` from another working
directory with only `--manifest-path` does not load this directory's Cargo
configuration. The host toolchain and target differ from the published binary
proof's Rust 1.98.1 / `x86_64-unknown-none` configuration.

## What the tests check

The thirteen tests check:

- SHA-256's `abc` known answer, every split of messages around SHA padding/block
  boundaries, empty slices, and the production two-input hash shapes.
- Noise's four-zero-byte / little-endian-u64 ChaChaPoly nonce encoding.
- 392 combinations of message length, associated-data length and nonce,
  including empty handshake payloads and the 65,519-byte transport maximum;
  exact ciphertext/tag equality and cross-decryption with patched Snow.
- Corruption of every byte of a sample ciphertext/tag, every shorter input,
  wrong key, wrong nonce, wrong associated data, and untouched rejected input.
- The published in-place encryption API's partial-write behavior when there is
  insufficient space for the tag. The adapter must establish capacity before
  calling it; rejection alone does not imply an unchanged output.
- HMAC and HKDF through the actual `confined-boundary::noise_nk` code, using
  both the old and candidate hash adapters.
- 128 full exchanges through that production NK engine, comparing both
  handshake packets and both directions' encrypted transport output. The
  exchanges cover the transport maximum, reject a repeated send, and use
  deterministic test-only entropy. Additional exchanges mix old and candidate
  primitives between endpoints.
- Authentication failure through the checked channel, including zeroing its
  entire caller-supplied plaintext buffer and poisoning subsequent attempts.
- The actual checked buffer bridge: capacity rejection without a cipher call,
  exact authenticated prefix and unchanged output tail, and full staging-buffer
  cleanup after both successful and failed decryption. A native-failure mock
  changes every staging byte before rejection, exercising the weaker failure
  premise rather than assuming that native failure leaves input unchanged.

The test-only `Candidate` implements the production primitive trait and changes
only hashing and authenticated encryption. Its staging, copying and cleanup
sequence executes [`confined_boundary::crypto_bridge`](../../../tee/boundary/src/crypto_bridge.rs),
the same source checked by Verus. Entropy, X25519 and explicit buffer
wiping delegate to the existing production adapter. This does not add assurance
to those operations.

## Checked source bridge

[`crypto_bridge.rs`](../../../tee/boundary/src/crypto_bridge.rs) proves the
conversion from the candidate's combined in-place buffer API to Noise's separate
input/output API. Successful encryption produces exactly the primitive's
ciphertext/tag result; successful decryption copies exactly its authenticated
plaintext. Both preserve bytes beyond the returned prefix. Invalid encryption
capacity leaves output unchanged and calls no primitive. Every decryption
rejection zeroes the complete output. Once staging exists, every initialized
staging byte is wiped before normal return, on either decryption outcome.

The proof is conditional on a native AEAD functional contract, a native wipe
contract, and the existing Rust allocation/standard-library premises. The pilot
implements those native methods in ordinary Rust for differential testing;
those implementations are not themselves checked by Verus against the contract.
It adds no confidentiality axiom. Its call trace proves cleanup order, not physical
erasure or the absence of native temporary copies. The production backend has
not been replaced. See [the bridge contract and limits](../../../tee/boundary/CRYPTO-BRIDGE.md).

The standalone module checks **4 obligations**, and its mutation regression
rejects **17 semantic changes** covering message/capacity limits, key/nonce/AD
forwarding, exact staging/copying, and required cleanup. Run with the pinned
repository verifier:

```sh
source scripts/env.sh
python3 tee/boundary/check-crypto-bridge-proofs.py
```

This runner deletes a stale success receipt before checking; compiler failures,
timeouts and resource exhaustion do not count as semantic mutation rejection.
Logs and the source-hash receipt are written under
`tee/boundary/target/crypto-bridge-regressions/`.

## Remaining implementation and machine-code obligations

These tests are useful migration evidence, not a quantified equivalence proof.
The typed Rust functions here deliberately use safe slices instead of the
published wrappers' raw C ABI. Direct use of the published theorems still needs
their exact linked code, calling convention, memory separation, stack budget,
address-range and processor hypotheses, or a proof adapting those hypotheses
to the selected platform. Neither a Cargo version match nor matching output
fixtures establish that connection.

The production hash uses a retained hasher with `finalize_reset` and patched
cleanup; the published SHA theorem covers a fresh hasher with consuming
`finalize`. The pilot adopts the latter sequence to expose this difference.
The production cipher uses detached APIs; the published theorem selected here
covers combined in-place ciphertext/tag buffers. In particular, production
decryption receives an output sized for plaintext, whereas the candidate API
needs space for the input tag. The test adapter calls the checked bridge to stage
ciphertext and wipe that staging buffer after success or failure. The source-level
copy and cleanup sequence is covered; its native primitive implementation, allocation/runtime
semantics and machine-code connection remain explicit premises.

No proof here establishes erasure of the candidate hash state, cipher state,
compiler temporaries, registers or all staging copies. In particular, enabling
new cleanup features changes the compiled code and requires corresponding
verification. The published memory-write frame permits stack writes; it is not
by itself a statement that all secret stack state is zero at return. The
test-only candidate adapter is therefore not an approved replacement for the
production erasure behavior.
