# Local key-lifecycle patch

This is the crates.io `snow` **0.10.0** source, retaining its upstream
Apache-2.0/MIT licenses, source, build script, examples and test vectors.
`UPSTREAM.json` records the downloaded archive SHA-256 and each preserved file's
original hash. `Cargo.toml.orig` remains unchanged for provenance. The active
normalized `Cargo.toml` carries the patch dependencies.

Production changes are restricted to:

- `Cargo.toml`: add the already locked `zeroize = 1.8.2`; activate existing
  Poly1305 0.8.0 and curve25519-dalek 4.1.3 zeroize support for the selected suite.
  Change `unsafe_code` from `forbid` to `deny` so only the two audited SHA
  destructor methods can locally permit the required unsafe operation.
  Exact-pin SHA-2 and its audited private field graph through feature-gated
  dependency constraints; these introduce no additional packages.
- `src/builder.rs`: wipe returned private-key vectors on `Keypair::drop`, and
  wrap owned PSK staging in zeroizing owners.
- `src/resolvers/default.rs`: wrap selected Curve25519 private keys and ChaChaPoly
  keys/staging/shared results in zeroizing owners; borrow ChaCha constructor key
  bytes instead of producing an extra converted key array; wipe SHA result arrays
  and retained SHA256/SHA512 objects using the flat-type audit below.
- `src/symmetricstate.rs`: wrap chaining keys, rollback checkpoints, HKDF outputs
  and split/cipher staging. `SymmetricStateData` is explicitly cloned rather than
  `Copy`, allowing each checkpoint's secret ownership to be cleared.
- `src/handshakestate.rs`: wrap DH output and owned PSK state/staging; borrow PSKs
  during processing. Optional KEM output staging receives the same wrapper, but
  optional KEM implementations are outside the approved suite/review.
- `src/types.rs`: wrap HMAC pads/inner output, HKDF staging and cipher rekey
  staging, including cleanup on early return.

No protocol, cryptographic arithmetic, nonce behavior or wire encoding changes
are intended. Adding `Drop` to public `Keypair` prevents directly moving its
fields; this repository transfers the private vector via `mem::take` into its
existing zeroizing owner and borrows the public field.

The independently compiled integration tests in `../../tests/crypto_erasure.rs`
observe initialized key bytes before actual allocator deallocation and check
the selected upstream X25519 and complete Noise NK known-answer vectors. They use
the workspace's locked dependencies and require none of upstream's optional
benchmark/test packages. Existing encrypted service tests also exercise this
patched dependency.

## SHA object destructor safety audit

The two `zeroize_flat_type` calls in the SHA resolver destructors depend on this
exact source field graph, inspected in the locked crates:

- `sha2` **0.10.9**: `Sha256` and `Sha512` are aliases of `CoreWrapper` containing
  `CtVariableCoreWrapper`; `Sha256VarCore` owns `[u32; 8]` and `u64`; `Sha512VarCore`
  owns `[u64; 8]` and `u128`.
- `digest` **0.10.7**: `CoreWrapper` owns only its core and `BlockBuffer`;
  `CtVariableCoreWrapper` owns only the inner core and `PhantomData`.
- `block-buffer` **0.10.4**: `BlockBuffer` owns a fixed `GenericArray<u8, U64/U128>`,
  a `u8` position and `PhantomData`. Position zero satisfies its eager-buffer
  invariant.
- `generic-array` **0.14.7**, `typenum` **1.20.1**: these concrete arrays recursively
  contain fixed byte arrays/byte fields and zero-sized marker fields. No heap
  storage, references, pointers or nested destructors occur in these types.

Thus all-zero is a valid bit pattern for every non-padding field; it is safe to
overwrite padding without reading it; there are no resources needing a nested
destructor. The operation runs only when the wrapper is being dropped and no
hashing method can later read that zeroed object. `zeroize` **1.8.2** writes every
byte with its volatile clearing primitive. It does not rely on a raw field offset
or reinterpret an arbitrary unknown type. Compile-time `needs_drop`, size and
alignment checks detect layout changes for supported architectures, but **do not
replace this field audit** when any listed dependency changes.

`use-sha2` activates exact manifest constraints for every audited crate, so an
incidental lockfile refresh cannot silently select an unaudited replacement.
Updating those constraints requires repeating the field audit, even when the
static layout checks still pass.

No test reads arbitrary SHA object padding to infer erasure: such a test could
be undefined behavior if the wipe regressed. The destructor safety argument is
the pinned type audit plus `zeroize`'s contract; the selected Noise known-answer
test checks hashing/derivation compatibility. Compression-function working
locals and compiler-created copies remain outside this object destructor claim.

This patch closes explicit Snow ownership omissions. It does **not** establish
erasure of all SHA/Dalek/other backend internals, compiler copies, machine state
or aborted processes. See `../../ERASURE.md` for the complete bounded claim and
remaining obligations. Re-review this patch and its inventory when upgrading
Snow or its primitives; do not silently drop it during dependency refresh.
