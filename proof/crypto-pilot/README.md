# Ciphertext receipt reduction pilot

This package proves one exact probability-preserving transformation on the
current production route: appending a public digest of ciphertext, including
its length prefix and any partial write, adds no distinguishing advantage to
the underlying view. It is a completed Verus pilot with executable source
correspondence. It is **not a proof of Noise, attestation, SHA-256, or the entire
service's computational security**.

## Checked result

Let `R` and `I` be two finite experiments with the same positive number `N` of
equiprobable random tapes. Their outcome sequences retain repeated values, so
`count(R, D) / N` is exactly the probability that distinguisher `D` accepts.
For a public transformation `F`, the proof constructs `D'(x) = D(F(x))` and proves:

```text
| count(map(R,F),D) - count(map(I,F),D) |
    = | count(R,D') - count(I,D') |
```

The denominators are unchanged. This is exact equality of rational acceptance
gaps, not a floating-point estimate, enumeration of small cases, or an axiom
asserting secrecy. It holds for every finite tape count and every distinguisher.
`data_processing` additionally proves that any all-distinguisher bound `B/N`
on the base distributions remains `B/N` after transformation. `coupling_bound`
derives a base bound from the number of common tapes on which views differ.

The particular `F` keeps the entire base view and appends each attempted receipt:

```text
F(view) = (view, [ prefix(u32_be(32) || H(ciphertext), cut) ])
```

Each base view includes the ciphertext, whether a receipt is attempted, and
the failure/truncation decision `0 <= cut <= 36`. Those decisions are explicit
allowed observations. Their occurrence is **not proved independent of secrets**;
that belongs to the base security experiment. Adding a digest to a truncated
view that did not already contain its complete input would not follow from
this result. Here the untrusted host sees the incoming ciphertext before the
client can acknowledge it, and production receipts require successful
authenticated processing of that full ciphertext.

`receipt_zero_loss` instantiates the exact reduction with this transformation.
`simulate_receipt` is an executable, checked simulator: its output equals `F`'s
receipt, and it performs exactly one digest query when a receipt is attempted
and zero otherwise. Its local `DigestOracle` contract specifies only the digest
result and query/input-byte counter increments, with no security axiom.
`finite_query_cost` proves the corresponding sum for at most `q` receipt
opportunities is at most `q` digest evaluations on at most `61466*q` input bytes.
`receipt_prefix_length` proves each attempted output has precisely the chosen
prefix length. The digest has no collision or pseudorandomness assumption for
this claim: any fixed deterministic 32-byte function works. Collision resistance
is still relevant to separate acknowledgement/authentication claims.

For a computational application, the constructed distinguisher runs the same
adversary with at most this public-hash work added. The existing code's SHA-256
implementation must implement the deterministic digest and have the claimed
running time. The theorem does not provide a Noise advantage bound or prove
efficient cryptographic implementations. Its `bounded` theorem quantifies all
predicates, giving a statistical statement; the exact per-distinguisher identity
is the reusable computational reduction once a resource-bounded base game is
proved. No asymptotic or numeric end-to-end security level is advertised.

## Production correspondence

The selected channel remains `Noise_NK_25519_ChaChaPoly_SHA256` in
[`tee/src/channel.rs`](../../tee/src/channel.rs). The current path generates a
per-enclave responder key, supplies the attested binding as the Noise prologue,
performs NK with empty handshake payloads, then uses the checked one-message
application budget. The production schedule runs the checked
[`noise_nk` core](../noise-refinement/README.md); Snow supplies its primitive
implementations through `tee/src/noise.rs`, not its handshake or transport state
machine. This receipt pilot does not establish the complete implementation's
computational correspondence to the [Noise specification](https://noiseprotocol.org/noise.html).

The executable [`effects::request`](../../tee/boundary/src/effects.rs) calls
`awaiting.finish` on the received ciphertext, then hashes `incoming[..n]`, then
emits a framed receipt. Its checked postcondition ties that exact hash input to
the authenticated response in the same session. The `production_request`
harness in [`src/lib.rs`](src/lib.rs) invokes this real function, imports its
freshly checked source contract, and proves the digest-origin and full
two-frame/partial-prefix relation. `production_receipt_prefix` identifies those
actual receipt bytes with the public transformation above. The harness does
not replace or silently alter production code.

The native [`protocol::request`](../../tee/nitro/src/protocol.rs) instantiates
that function with `ReceiptHash`, which delegates to `Sha256::digest(bytes)`.
The check script requires the reviewed call-site anchors and fingerprints the
complete native source. This is an explicit source correspondence audit, **not
a proof of the native adapter body, dependency implementation, or compilation**.
The imported boundary's I/O, cryptographic, and other primitive contracts remain
conditional until the separate adapter and primitive tracks discharge them.

## Reproduce and inspect the evidence

From the repository root:

```sh
source scripts/env.sh
export RUST_MIN_STACK=67108864
bash proof/crypto-pilot/verify.sh
python3 proof/crypto-pilot/check.py
```

The first command verifies and compiles the current boundary source, imports
that exact checked contract, and verifies/compiles the pilot with `--no-cheating`.
The second repeats the baseline and requires seven semantic mutants to fail:
wrong probability sample mapping, overcounted acceptance, hashing empty input,
omitted framing, omitted digest-query accounting, an extra simulator hash query,
and **changing the actual
production receipt to hash private plaintext**. Parser/type errors, solver
resource failures and timeouts do not count as mutation rejection.

The script writes an unsigned check receipt and individual logs under
`target/crypto-pilot/`. It records source and verifier-distribution fingerprints,
proof counts and commands, removes an old receipt before starting, and refuses
evidence if inputs changed during the run. This evidence covers its recorded
source snapshot, not another checkout or the linked enclave image. The root
release gate requires this check before accepting a candidate release.

## Tool feasibility and next step

The existing pinned Verus toolchain can express and check this finite-probability
reduction without new axioms or a probabilistic runtime. It is suitable for this
bounded postprocessing slice. It does not establish that a complete active Noise
game proof is practical in Verus.

The read-only `probe-tools.sh` records tool availability when invoked. The
initial pilot probe found EasyCrypt, OPAM, OCaml, Nix and Docker absent; later
CryptoVerif and HOL Light work installed isolated OCaml/OPAM toolchains. The
initial network/bootstrap observations and the lack of prebuilt assets for
EasyCrypt `r2026.10` describe that probe, not current host availability or a
limitation in EasyCrypt. No EasyCrypt proof is part of this package.
Its [official installation guide](https://github.com/EasyCrypt/easycrypt/blob/main/INSTALL.md)
describes the OCaml/OPAM and solver toolchain, and its
[logic tutorial](https://easycrypt.gitlab.io/easycrypt-web/docs/tutorials/introduction-itp-program-logics/easycrypt/)
describes probabilistic and relational proof support.

The subsequent [CryptoVerif NK models](../noise/README.md) already provide a
pinned, resource-parameterized protocol result, and the
[production NK refinement](../noise-refinement/README.md) checks the actual byte
schedule under primitive contracts. Their concrete cryptographic instantiation
and composition with the complete service remain open. Apply this zero-loss
receipt reduction after that service experiment identifies the ciphertexts and
all admitted receipt/failure observations; it does not supply the base channel
bound. The [formal assurance plan](../../docs/formal-assurance-plan.md) tracks
the remaining primitive, adapter, simulator and compiled-execution obligations.
