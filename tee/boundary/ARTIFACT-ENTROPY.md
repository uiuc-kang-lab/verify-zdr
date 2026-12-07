# Checked artifact loading and entropy filling

The production artifact loader and NSM entropy adapter execute the checked
control flow in `src/artifact_loader.rs` and `src/entropy.rs`. The native methods
implement narrow allocation, single-read, hash, decoded-response, and wiping
contracts. Those native implementations remain trusted; these proofs do not
prove SHA-256, the allocator, `Read`, the NSM driver/device, or `zeroize`.
The separate [native-wipe checker](../../proof/native-wipe/README.md) certifies
the linked `clear_bytes` helper and Noise adapter when its fresh replay passes.
Its conditional HMAC theorem covers both pads from function entry to return
under native hash domain, return and frame premises. The complete loader/NSM
callers and their destructor paths remain open.

## Authenticated owned artifact

`tee/src/artifacts.rs::authenticate_private_copy` delegates to
`artifact_loader::load`. The checked code rejects zero and over-limit lengths
before allocation or reads, including lengths above `isize::MAX`. For admissible
lengths it makes exactly one private buffer allocation. Short reads advance by
the actual reported count; interruptions retry; zero progress before completion
rejects truncation. A separate one-byte read rejects trailing data and retries
interruptions. The proof does not claim termination for a blocking or repeatedly
interrupted source.

Successful loading establishes that the actual immutable buffer has exactly the
requested length, is exactly the successful reads appended to the received-byte
trace, and hashes to the supplied digest under the primitive hash model. The EOF
condition means the probe reported zero bytes at that instant. A host can append
to its file later, but the authenticated private copy is the only backing exposed
to consumers. The returned `Authenticated` capability has private fields and
exposes only immutable bytes and its digest; it has no mutable borrow, clone, or
buffer-extraction API. Production uses the privately owned `SecretBuffer`.

Every returned failure after allocation invokes clearing exactly once; clearing
is specified to preserve length and overwrite all buffer bytes. Production also
retains `SecretBuffer` drop zeroization. Success leaves disposal to that owned
buffer's normal drop. These are source-level cleanup guarantees for returning
operations, conditional on native wiping. Allocation abort, process termination,
compiler/register copies, and physical memory disposal remain separate premises.
The one-byte native EOF probe uses its own `Zeroizing` buffer.

The native adapter preserves error classification: `UnexpectedEof` during the
exact read is truncation, while the same error during the trailing probe is a
read error. Error values expose classifications, not host-provided strings or
artifact bytes. Digest integrity additionally requires a trusted expected
digest, correct SHA-256 implementation, and the appropriate collision/second
preimage security assumption; hash equality alone does not prove that hardness.

## Entropy copy and permanent failure

`tee/nitro/src/nsm.rs::Nsm::try_fill_bytes` invokes `entropy::fill` through a
native source that maps exactly one NSM `GetRandom` reply to an owned byte chunk.
Unexpected/error replies map to failure. The checked loop copies the actual
reply prefix needed to fill the destination and wipes every complete temporary
chunk, including unused suffix bytes. Initialized-slice cleanup delegates to
`memory::clear_bytes`. The separate native spare-capacity wipe preserves the
vector's initialized length and is outside that helper's certificate.
The loop makes at most one request per destination
byte; successful nonempty chunks advance the offset. A native request may still
block, and no device availability property is claimed.

An empty/error reply permanently sets the caller's failure flag and wipes the
entire destination, including bytes from preceding successful chunks. An already
failed source makes no further requests, wipes the new destination, and fails
even for an empty destination. An unpoisoned empty destination succeeds without
requesting entropy. Success proves exact output bytes from the concatenated
actual replies, not randomness quality, freshness, independence, unpredictability,
or the security of a generated cryptographic key. Those require the NSM and
cryptographic assumptions. The same `Nsm.failed` flag is also poisoned by failed
attestation; native evidence dispatch remains outside this loop proof.

## Evidence and limits

Run from the repository root after `source scripts/env.sh`:

```sh
python3 tee/boundary/check-loader-entropy-proofs.py
cargo test --manifest-path tee/Cargo.toml -p confined-boundary --test artifact_loader --test entropy --locked --offline
cargo test --manifest-path tee/Cargo.toml -p confined-tee artifacts::tests --locked --offline
cargo check --manifest-path tee/Cargo.toml -p confined-nitro --no-default-features --features service --tests --target aarch64-unknown-linux-musl --locked --offline
```

The proof regression harness copies both actual checked modules and the actual
`same_digest` helper into an isolated crate, verifies all 11 obligations with
`--no-cheating`, and requires 26 semantic mutants to fail proof obligations.
It does not substitute helper assumptions or count compilation errors/timeouts
as successful rejection. The ten focused runtime tests cover short/interrupted
I/O, every partial failure prefix, cleanup before buffer drop, trailing data,
actual hash mismatch, poisoned reuse, and complete entropy-chunk disposal. Seven
native artifact tests exercise the real SHA-256 and owned-buffer adapter.

The Linux-only native NSM tests, including reuse after poisoning, are compiled by
the final command. They are not executed by a macOS test run. Linux execution and
Nitro hardware acceptance remain distinct qualification evidence. Formal
contracts and their native implementations still need review together; these
scoped results do not establish whole-service machine-code refinement or a
complete syscall/device proof.
