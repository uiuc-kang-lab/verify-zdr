# An observer signature for a completed reference session

A reviewer can bind one trusted observer key to the TCP archive and to the exact key that verified the approved release. The existing TCP archive records its release-receipt content digest. Two signers can sign identical receipt content and produce that same digest. Its transfer record also needs an independent source of observer identity. The optional witnessed-session command records both public-key fingerprints and checks them again on replay. [TCP collector and observation scope](OBSERVER-TCP-RETURNS.md) · [Witnessed capture and replay](qualify_witnessed_session.py)

The operator or reviewer supplies the authorized release-receipt content digest, release-verification key, signed release directory, trusted ARM64 client, service profile and reviewed offer verifier through trusted channels. The reviewer separately pins the observer’s public key and determines which host and signing procedure it is authorized to represent. This mode uses different credentials for those two roles. The two archived fingerprints use SHA-256 of the exact DER SubjectPublicKeyInfo emitted by OpenSSL. Before acquisition and replay, the verifier separately compares the keys’ public signing components. Its supported comparisons are the named EC group and point, the RSA modulus and exponent (including RSA-PSS keys), and the DSA public parameters and value. Equivalent supported encodings have a single signing identity. The provided pins must still match the original fingerprints on replay. The original signature check also applies the restrictions on each supplied key. The verifier requires a supported comparison before reporting distinct keys. Organizational independence, secret generation and custody remain external. The signed release binds the client policy. Determining whether that release and policy are current, revoked or appropriate for a given tenant is the reviewer’s responsibility.

Capture and replay accept an optional `--expected-release-signer-spki-sha256 "$APPROVED_RELEASE_SPKI_SHA256"`. Obtain this lowercase SHA-256 through the operator’s independently authenticated channel. Both commands compare it to the exact SPKI of the snapshotted release-verification key before opening a relay or replaying an archive. The result reports `release_signer_spki_der_sha256` when the comparison and the package signature both pass. This also works with earlier reviewed v1 and v2 archives. V1 authenticates the recorded signer fingerprint. V2 also authenticates the proof selection at capture. In the ordinary package validator, combine the same signer option with `--verify-eif-bootstrap` to obtain the corresponding `offline_qualification_sha256` for `--expected-qualification-sha256`. [Package verifier](../RELEASE.md#match-the-signed-release-to-the-arm64-application-proofs)

## Capture on the trusted observing host

Use a permitted relay for the selected service. Capture consumes one reference session. Set the output path to a new file and obtain the verifier digest from a trusted source.

```sh
args=(--directory "$APPROVED_RELEASE" --verification-key "$PINNED_RELEASE_KEY"
      --expected-release-sha256 "$APPROVED_RECEIPT_SHA256" --trusted-client "$TRUSTED_CLIENT"
      --service-profile "$APPROVED_PROFILE" --offer-verifier "$OFFER_VERIFIER"
      --expected-verifier-sha256 "$VERIFIER_SHA256" --observer-key "$PINNED_OBSERVER_KEY"
      --archive "$WITNESSED_SESSION")

python3 -B tee/release/qualify_witnessed_session.py capture "${args[@]}" \
  --observer-signing-key "$OBSERVER_SIGNING_KEY" --relay "$AUTHORIZED_RELAY"
```

The wrapper verifies the signed release and measures its EIF and bootstrap against the selected profile. The existing collector launches the snapshotted client, checks process ownership of its loopback peer, forwards all seven protocol frames, checks its successful public answer and observes the final local EOF. Before signing, the wrapper replays that exact collector archive with the reviewed offer-verifier executable at every whole second in the recorded verification window. This verifies the challenge and offer bytes against the signed policy and checks the ciphertext receipt and socket outcomes. In a v2 witness the observer signs the archive hash, signed release content digest, both key fingerprints, the wrapper source hash and the qualification returned by the release validator. The single published envelope contains the signature and the entire collector archive. Keep the reported `witness_sha256` in an independent record identifying the intended run.

## Proof selection at capture

The same signed package can acquire new proof receipts as verification progresses. The signed `proof_selection` binds the service profile and SHA-256 of the entire validated release report, including measured EIF data and the scope of conditional claims. It also records the counts and SHA-256 digests of two maps. One maps each JSON pointer ending in `proof_sha256` to its digest. The other maps evidence paths to digests. Those map commitments use the same serialization as the reference release qualification.

The whole-report digest is SHA-256 of sorted compact JSON with the final newline produced by `gate.canonical(report)`. To preselect an exact qualification, compute this digest from the output of the signed release validator with `--verify-eif-bootstrap` and the same reviewed proof checkout. Supply it as `--expected-qualification-sha256` on capture or replay. A mismatch ends capture before the relay opens. Keep the original qualification report and proof checkout so an independent reviewer can reproduce the signed selection after the catalog changes.

## What is known before the request header

The collector launches the client with the public reference prompt `What is 2 + 2?` and a token limit of eight. Before either peer sends a request, a reviewer can compute its four-byte header as `0000002f`. The 14 prompt bytes, eight-byte request prefix and 25 bytes of channel overhead give 47 bytes. This prediction applies to the selected public case. A private prompt chosen from a length menu requires its own source for any information used before the first header byte. [Frame length contract](../../proof/client-session-frames/README.md) · [Native allocation and delivery deadline](../../proof/public-allocation-header/README.md)

The signed TCP record identifies operations on the trusted observer’s two sockets. The observer first requests four bytes from its client-facing socket. It finishes receiving the header, requests the indicated body, and receives the whole body before sending the frame to the relay. Its monotonic call brackets establish this order, even if a receive returns only part of the requested bytes. The record contains no event delivering a client allocation size or control-flow edge to a simulator. A client-host observer would need separate evidence of the authorized source, same-connection attribution and actual delivery before the relevant deadline. [Observer and recorder](observer_tcp_returns.py) · [Two-profile offline check](test_reference_witness_scope.py)

For an approved offer, the measured binding identifies the client challenge, advertised responder public key, deployment identity and selected PCRs. The capture records the designated relay address. Establishing a lawfully available service with the corresponding private key, continuing transport state and permitted operations in each experiment requires independent enrollment and custody evidence. A completed observed request supplies one transcript. A production acceptance or continuation rate requires a population. [Measured offer](qualify_client_session.py) · [Fixed-route service assumptions](../../proof/fixed-route-approval-frontier/README.md)

## Independent historical replay

Use the reviewed collector and dependencies, the pinned public keys, the chosen release and the independently retained witness digest. For a v2 witness, it checks the observer signature and recomputes the complete proof selection from the signed package before replaying the TCP archive. A successful comparison gives `capture_proof_selection_bound: true`. Witnesses from either reviewed v1 collector retain their earlier replay behavior and report `capture_proof_selection_bound: false`. V1 signed the archive, package digest, identities and collector source. Its statement had no proof selection, so requesting a specific qualification digest rejects v1. The witness authenticates the observer’s endorsement. The release signer’s package signature has its original scope. Replay has no signing-key or relay argument.

```sh
python3 -B tee/release/qualify_witnessed_session.py replay "${args[@]}" \
  --expected-sha256 "$INDEPENDENT_WITNESS_SHA256"
```

The result labels this operation `historical_replay`, reports `distinct_public_signing_components_checked`, and includes the recorded approval, timestamps, release measurement and TCP returns. A signature authenticates the observer’s endorsement of those bytes. Trust in the observer host, its key custody, clock, client entropy and use of the capture procedure is an external premise. The client supplies the challenge and AWS verification uses the returned attestation document. Historical replay issues no new challenge or Nitro report. A single completed request supplies neither a population acceptance rate nor evidence of service-side disposal. This optional workflow leaves earlier unsigned archives available through their original collector and independent digest.

The regression tests use real release and observer signatures and a local loopback client. The package selector and Nitro verdict are fixture interfaces. They exercise the same release signed under two keys, credential substitutions, modified wire records, failed clock-window verification and historical replay. Keeping the signed package and both keys fixed, the tests independently change a proof’s output location, an evidence path, its digest, and a returned qualification condition. Each change fails the v2 comparison. [Regression tests](test_qualify_witnessed_session.py)

```sh
(cd tee/release && python3 -B -m unittest test_qualify_witnessed_session)
```
