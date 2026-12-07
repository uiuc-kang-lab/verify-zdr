# Attested client ownership and receipt observations

The trusted Nitro client uses the checked evidence-to-claims adapter before
constructing its Noise initiator. For a request that reaches an established
session, the Verus proof links the actual offer prefix read by the client to
the approved endpoint and the client receipt observation. The proof covers
stops and failed writes within either frame.

## Attestation and epoch ownership

The [production client entry](../../tee/nitro/src/bin/client.rs) calls
`connect_nitro`. Its [checked adapter](../../tee/boundary/src/nitro_client.rs)
runs the existing COSE and restricted PKI verifier using the compiled AWS root
and wall-clock reading. On acceptance the adapter copies the verifier's Nitro
platform, PCR measurement, report data, debug, application-enclave and TCB
fields directly into the checked client policy. The Noise constructor supplies
SHA-256 and the initiator. Other users of the generic protocol API can still
select their own evidence verifier.

The [joint theorem](../../tee/boundary/src/receipt_gate.rs) specializes the
actual checked connection and request driver to this adapter. An established
connection has an offer prefix from the receive buffer whose evidence passed
the root-path, freshness, signing-input and signature checks. Its claims satisfy
the operator's policy. Its transport uses the approved key and binding to the
actual challenge and deployment digest. Requests stop when connection fails.

For any finite monitored log, `approval_owner` shows that the approved
challenge, responder key, deployment and measurement match a unique
key-owning epoch, or one of these explicit conditions holds.

- No logged issuance has the accepted measurement and report data.
- Two distinct *encountered* binding preimages, or two distinct deployment
  preimages, have equal digest bytes. The proof decodes the fixed-width fields
  at their actual offsets and compares only an approved tuple and a matching
  issuance.
- The same responder public key bytes occur in distinct logged epochs,
  including an epoch that matches the approved tuple.

The log index identifies the epoch. The checked server offer supplies its
issued evidence and exact report binding. A trusted issuer/monitor and platform
must account for which epoch made each report, its PCR measurement, key custody
and the completeness of the log. An absent entry can represent missing
instrumentation, a compromised attestation premise or a signature forgery.
A signature advantage bound requires a separate reduction. The theorem does
not assume globally collision-free SHA-256 or unique sampled keys.

## Receipt gate and readout

A receipt attempt requires a fully written request frame, an authenticated
response on the approved session and Noise transcript, and a well-formed
response with the original request ID and approved limit. It can expose zero
through 36 more bytes, including a partial length prefix or a failed flush
after all bytes were written. The simulator takes the permitted request and
receipt attempt flags and accepted byte count from `Schedule` / `Transfer`,
the outgoing ciphertext and the received ciphertext. It reads the digest
only after the four receipt length bytes; at most one public digest is needed
per reconstructed report. For shorter cuts, changing the entire response
ciphertext leaves the output equal.

For every finite weighted coupling and Boolean test on an observed request
report, both directions of the difference in win counts are bounded by the
total weight of draws with mismatched phase/cut leakage, visible request
prefix, visible receipt length, or a required response ciphertext. With
positive total weight, division by that weight gives the corresponding
probability inequality. The coupling and its mismatch mass are inputs.
The [Noise packet game](../noise-packets/README.md) supplies distinct
computational secrecy and authentication results for its own modeled
distribution.

Outstanding work includes deriving a joint coupling of attestation generation,
independent entropy, Noise packets, actual handler output, leakage and
adaptive scheduling across sessions. Signature and hash assumptions, concrete
X25519 and AEAD refinement, trustworthy clock/root provisioning, and native
image and platform behavior remain open at the application boundary. Native
receipts apply to their recorded binaries. The source change to the trusted
client requires a fresh executable and release binding.

## Replay

From a toolchain-equipped checkout run `python3 proof/attested-receipt/check.py`.
The gate verifies the whole boundary crate with `--no-cheating`, requires six
semantic proof failures on mutated copies, builds the real client binary's
test target, and runs the Nitro library, session and observable-write suites
offline. The library checks include a signed fixture with a local test root,
its field mapping, expiration rejection and rejection under the production
AWS root. The gate writes per-control logs and a source-bound receipt to
`target/attested-receipt/`.

## Selected ARM64 client

A separate native result now follows the selected ARM64 client from its original TCP connection routine through the offer, pinned-root and signature calls, actual policy comparisons and first Noise flight entry. It checks the sent challenge, received responder key and parsed report binding under the stated parsing, clock, cryptographic and allocator contracts. A read-only observer also exercised the unchanged client against four rejected offers over real loopback TCP. [Native approval path, assumptions and evidence](../client-approval/README.md)
