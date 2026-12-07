# From a monitored approval to the service's completed response

For a successful client and service run, `owned_duplex_session::completed` proves that the client's output is the complete result of the handler call on the client's request body. The two arguments are capabilities returned by the endpoint wrappers. The service capability carries the actual handler before and after the call. The client capability carries the original output and the approval used by the transport. The theorem connects these endpoints when their two complete stream segments match and their cryptographic primitives agree on the inputs specified below. [Constructors and theorem](session.rs)

## What was sent and returned

The client constructor calls the monitored authorization, handshake, write, read, receipt and output path. The service constructor calls `effects::serve` once. On success, its exchange witness is tied to the transport, plaintext and ciphertext in that call's third recorded emission. The theorem identifies the attestation offer, challenge, responder key, binding and deployment across both endpoints. It proves that the request opened by the service contains the exact client body. The handler history gains exactly one call with that body, the produced bytes and its completion status. The completion length equals the released output length and the output equals that many initial bytes of the handler's produced buffer. The receipt on both sides is the digest of the exact encrypted response. [Duplex proof](../duplex-application-response/README.md) · [Monitored client](../monitored-client-session/README.md)

The relay premise compares the entire byte suffix in each direction, measured from the beginning of each call against its actual input and output ledgers. The Noise premises say that matching sender and receiver states agree on opening the observed request and response ciphertexts in their respective directions. The two digest premises equate the client and service computations on the deployment preimage and the binding preimage from this exchange. The client's checked clock, policy decoding, Nitro root and agreement between the authority and monitored signature oracle enter through its constructor.

## Who owned this transport at the approval decision

Immediately after the successful `client::approve_monitored` return and before the first Noise write, the instrumented caller takes a ghost snapshot of the actual oracle state, clock, source check log, prior verification count and observed trace. The count identifies the checks for this approval even when earlier checks have identical bytes. On successful session completion the snapshot still equals the corresponding final port values. The proof derives the approval and epoch positions from this capture. [Snapshot](cut.rs) · [Checked placement and erasure](stage.py)

An issuer implementation of `IssuerHistory` associates its state with its annotated enrollment, signing and epoch rows. For the ownership interpretation, those rows must faithfully record the issuer through the captured approval decision. The theorem's `supported` predicate equates their complete projection of finished verifications with the observed port trace and requires root enrollment before the first certificate check. Under those premises either one epoch uniquely owns the transport's responder key and matches the challenge, approved measurement and deployment, or the decision snapshot exhibits one of five events.

- Distinct binding preimages give the relevant digest collision.
- A responder epoch reused the accepted epoch's key.
- The issuer previously signed the exact accepted report input, and every such signing lacks a valid provisioning note at its signing time.
- A verified delegation reaches a child key without enrollment after an accounted chain prefix.
- A successful verification under an enrolled signer has no earlier signing of that original raw message.

The handler and receipt conclusions apply independently of these additional issuer conditions. The theorem concerns successful, ordinary source executions. A deployment must supply truthful issuer records, actual transport and digest contracts, any required native-to-source correspondence, a qualified application handler and its release evidence. This replay measures no hardware execution or cryptographic failure probability. [Ownership proof](../monitored-session-owner/README.md)

## Replay

From the repository root with the pinned Verus toolchain available, run

```sh
source scripts/env.sh
python3 -B proof/owned-duplex-session/check.py --check
```

The checker verifies the combined crate with one worker and `--no-cheating`. It reconstructs and checks each parent's independent staged crate and compares the shared declarations used in the combination. It erases the new ghost changes from the three monitored caller bodies and checks the snapshot's precise source location. A placement control moves the snapshot before approval while leaving runtime tokens equal. Three theorem mutations remove one relay equality, exchange the responder key with the challenge, and digest the request ciphertext for the response receipt. Each must produce a Verus proof failure.
