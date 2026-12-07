# Reusable X25519 and P-384 implementation proofs

This is an evidence inventory, not a claim that the current service uses these
implementations. The production dependency graph still selects Dalek 4.1.3 for
X25519 and OpenSSL 3.6.3 (through `openssl` 0.10.82) for attestation's P-384
verification. The native Noise adapter calls `MontgomeryPoint::mul_clamped` and
`mul_base_clamped`; the checked channel separately rejects an all-zero shared
secret. Changing a library requires preserving that rejection and the existing
secret ownership/cleanup behavior.

## Best route for the existing ARM64 machine proof track

**s2n-bignum already has full X25519 machine-code proofs on both ARM64 and
x86-64.** We can reuse those instead of proving Dalek arithmetic from scratch.
Pin inspected here: `3ab28d28cda13171b41b572cb97091d9737810b9`.

The ARM64 byte API has these published theorem statements:

- `CURVE25519_X25519_BYTE_SUBROUTINE_CORRECT`: the 32-byte output is
  `rfcx25519(n, X)` for the two 32-byte inputs, with no assumption that the peer
  input is already a valid prime-order point.
- `CURVE25519_X25519_BYTE_SUBROUTINE_SAFE`: the event trace depends on public
  addresses, code location and return address, rather than secret input values;
  reads/writes stay within the specified input/output/stack regions.

The proof checks the exact object bytes. Its preconditions include loaded code,
the ARM64 calling convention, a 16-byte-aligned stack and nonoverlapping code,
output and scratch regions. This variant uses 384 bytes of stack scratch and
has a 0x27f8-byte code region. Its postcondition **does not require the scratch
stack or caller-saved registers to be cleared**. The library's mathematical
correctness and memory-safety theorems cannot be presented as an erasure theorem.
[Pinned X25519 proof](https://github.com/awslabs/s2n-bignum/blob/3ab28d28cda13171b41b572cb97091d9737810b9/arm/proofs/curve25519_x25519_byte.ml)

The integration can therefore use a narrow fixed-array FFI adapter, preserve the
checked channel's all-zero rejection, and discharge the actual machine calling
conditions. A separate checked assembly shim can clear its owned scratch region
and permitted registers after the call; its proof must account for the callee's
stack extent, saved registers, output and return control. Merely adding
`Zeroizing` around the Rust input/output does not establish that claim.

Correct RFC 7748 arithmetic also does not by itself discharge the computational
Noise model's Diffie-Hellman assumptions. The bridge must relate clamped scalar
sampling, noncanonical encodings, low-order inputs and twist inputs to that
model, or use a computational theorem that already models X25519's actual input
domain. This is a separate mathematical composition obligation, even after the
implementation theorem is reused.

s2n's own soundness review distinguishes object-code correctness from the
remaining ISA/loader, caller-precondition, operating-environment and proof-tool
assumptions. The model is sequential user-mode execution and does not cover
speculation, caches or every hardware effect. These limitations are compatible
with this repository's stated hardware/OS assumptions and excluded physical
side channels, provided they remain explicit.
[Pinned soundness review](https://github.com/awslabs/s2n-bignum/blob/3ab28d28cda13171b41b572cb97091d9737810b9/SOUNDNESS.md)

## What P-384 evidence does and does not cover

s2n-bignum supplies P-384 field arithmetic, point addition/doubling, and scalar
multiplication. For example, `P384_MONTJSCALARMUL_SUBROUTINE_CORRECT` relates its
Montgomery/Jacobian output to mathematical group exponentiation, assuming its
input represents a point in the P-384 group. The corresponding safety theorem
covers its memory/event trace. This gives substantial reusable arithmetic, but
it is **not an ECDSA verification theorem**: scalar range checks, public-point
validation, hash interpretation, modular inversion, the two scalar products,
point addition, infinity handling, coordinate conversion and the final
comparison must still be composed and checked.
[Pinned scalar-multiplication proof](https://github.com/awslabs/s2n-bignum/blob/3ab28d28cda13171b41b572cb97091d9737810b9/arm/proofs/p384_montjscalarmul.ml)

The current AWS-LC verification repository is useful for specifications, but
does not close this gap by substitution. At pin
`797302470c1703cbb1a3a6fa98daffef0bfd3d80`, its older P-384 ECDSA row is commented
out of the published coverage table. The accompanying caveats explicitly
assume the public double-scalar multiplication used by verification and identify
cross-tool/specification assumptions. That result is also about configured
AWS-LC builds, not the OpenSSL 3.6.3 dependency selected here.
[Pinned AWS-LC coverage and caveats](https://github.com/awslabs/aws-lc-verification/blob/797302470c1703cbb1a3a6fa98daffef0bfd3d80/README.md)

For attestation, P-384 verification receives public certificate/COSE data. Its
immediate obligation is correct acceptance/rejection and bounded memory effects.
No enclave private signing key is involved. That makes a small restricted
verifier over the already checked raw point, digest and `r || s` boundary an
appropriate integration target; importing an entire generic PKI stack is not
necessary. Such a theorem would establish equivalence to the ECDSA acceptance
relation. ECDSA unforgeability and the hash function's required security remain
computational assumptions that must be stated in the service-level composition.

## Source-level alternatives

HACL* pin `f557259007db9933442dde10aa995c1b00bd3446` contains verified X25519,
including byte decoding, clamping, Montgomery-ladder computation and canonical
output encoding. Its F* contracts establish memory safety, functional
correctness and source-level secret independence. Reuse through generated C
retains the extraction/compiler connection as an assumption unless separately
verified.
[HACL* specification](https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/specs/Spec.Curve25519.fst),
[HACL* exported interface](https://github.com/hacl-star/hacl-star/blob/f557259007db9933442dde10aa995c1b00bd3446/code/curve25519/Hacl.Curve25519_51.fsti)

Libcrux pin `24330863b3d1d4179e4bcea8cef6bf6fa313057e` exposes HACL-derived safe
Rust X25519 without heap allocation. Its array API enforces 32-byte inputs, and
the ECDH adapter propagates the underlying rejection result. This is a plausible
Rust-only integration route, but the generated-code chain, top-level wrappers,
Rust compiler and secret cleanup still need their own evidence. The library's
P-384 crate implements ECDH, identifies Fiat-Crypto/AU-Curves arithmetic, and
explicitly discourages direct use; it supplies no complete P-384 ECDSA verifier.
[X25519 scope](https://github.com/cryspen/libcrux/blob/24330863b3d1d4179e4bcea8cef6bf6fa313057e/crates/algorithms/curve25519/Readme.md),
[X25519 adapter](https://github.com/cryspen/libcrux/blob/24330863b3d1d4179e4bcea8cef6bf6fa313057e/crates/algorithms/curve25519/src/impl_hacl.rs),
[P-384 scope](https://github.com/cryspen/libcrux/blob/24330863b3d1d4179e4bcea8cef6bf6fa313057e/crates/algorithms/p384/Readme.md)

Fiat-Crypto is another reusable arithmetic source. Its generated field routines
are useful components, including Dalek's optional Fiat backend; selecting that
backend does not by itself prove the Montgomery ladder, serialization, protocol
adapter, compiled binary or erasure. The inventory inspected here is pinned to
`3d2880ef2803faa9385589a81a835d5828eb3d38`.
[Fiat-Crypto source and build instructions](https://github.com/mit-plv/fiat-crypto/tree/3d2880ef2803faa9385589a81a835d5828eb3d38)

## Local replay status

The isolated s2n/HOL Light replay harness lives in `curves/`. It does not alter
production cryptography, link upstream code into the service, or turn an
upstream theorem into a service acceptance claim. The checker writes its
receipt into the chosen `--output` directory (by default
`target/crypto-reuse-curves/receipt.json`). Only a completed receipt with
`passed: true`, both required theorem names and matching source/tool/log hashes
establishes a local replay. Source checks, dependency setup and an object build
alone do not. See [the replay instructions](curves/README.md) for the recorded
setup attempts and reproduction commands.

The full 2026-11-27 local ARM64 replay passed both required theorems after a
fresh HOL/native build, and its independent receipt/source/tool/log validation
passed. The [durable historical summary](../../assurance/evidence/crypto-reuse-2026-11-27.json)
retains its hashes and scope; full generated logs are not shipped in a fresh
clone. This result proves neither the production Dalek implementation nor a
Rust caller's compliance with the s2n preconditions. The remaining integration
sequence is to connect the exact proved object and adapter, prove their cleanup,
and compose a restricted P-384 verifier over reusable proved arithmetic. New
source/tool snapshots require their own replay and validation.
