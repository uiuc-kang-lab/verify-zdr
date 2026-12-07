# Which responder owns a fresh approval?

The public fresh-issuance bound requires an authenticated return with the same signed input and measured epoch as a client approval. A caller could previously ask the restricted issuer to sign for a public key it supplied. This article traces one provisioned responder's own key generation, issuance, source handshake and actual retained transport. An accepted fresh issuance can also belong to a stopped handshake or to a different earlier return. [Fresh issuer coverage](../fresh-issuer-coverage/README.md) · [Measured public handshake](../ideal-attestation/MEASURED-PRELUDE.md)

## One protected epoch

The monitored provider calls the underlying service primitive to generate its keypair. The generated private value and public key go to its responder constructor together with the service's calculated binding. Only a successful constructor arms the subsequent evidence call. That call consumes the saved session, authorizes the claim under the provisioned context and asks the restricted issuer once. The issuer receives the constructor's public key and the challenge read from the public stream. On a usable response, the auditor scans the actual returned document. The service sends these same evidence bytes in its offer. The ordinary service evidence API receives only the binding digest. The candidate adapter also carries the provisioned context and measured release fields, and the monitored caller fills its challenge from the frame it just read. The context label comes from provisioning. Key uniqueness and secret-key entropy are separate properties of a deployment. [Concrete provider](provider.rs)

The checker specializes the original `server::start` body by resolving its existing primitive calls on this provider and adding erased assertions. It uses the original `server::Started` and its consuming `finish`. The measured responder takes the contiguous framed challenge, offer, first flight and second flight from `effects::serve` through the second flush. Existing proof assertions remain in place. The monitor supplies the received challenge and approved limits to this provider and returns an audit snapshot on each ordinary exit. The peer supplies public framed bytes. The protected holder receives the original affine `Established` handle only on success. [Start contract](start.rs.in) · [Flight contract](flight.rs.in)

For a denied, missing or malformed issuer response, the snapshot retains the actual before/after activity. The empty suffix also covers a stop before issuance. An offer or handshake delivery attempt can have a short write. If the final write or flush fails, the snapshot still identifies the issuer return and the attempted reply, and the caller receives an error. A successful handle retains the same responder key, binding, two-message transcript and server role. Its transport begins with empty sent and received application-record histories. The proof covers ordinary returns. A worker still suspended inside an operation requires the separate platform scheduler correspondence.

## Binding an actual client approval

The separate public client entry calls `setup::test_offer`, which runs `client::approve` under the supplied production Authority and Initiator contracts. Its input is the offer the observer supplies for that approval test. The audit comprises the frozen prior archive, earlier post-draw returns and this protected run's observed issuer suffix. The proof uses the original monitor on the client's actual verified bytes, including its leaf, COSE signing input, challenge, responder key, deployment and measured PCR digest. [Client and epoch join](application.rs)

For an accepted trial outside an archive hit and the signing/provisioning/binding exceptions, `fresh_to_responder` yields three alternatives.

- A specifically indexed earlier return accounts for the accepted signing statement.
- This call's return accounts for it, and the protected run stopped without returning its transport.
- This call's return accounts for it, and its surviving server transport has the client's approved responder key. The returned claim and transport share the same Noise binding. Both public flights, the actual framed challenge and the bare transport's initial record state are accounted for.

If every earlier returned claim has a different public key from the approval, the earlier alternative is impossible. The empty earlier list discharges this test directly. Independently, distinct provisioned slots or chronologically nonoverlapping completed calls identify distinct returned records even when a public key is reused. These criteria can be checked using the public keys and enrolled event positions. The monitor derives transport ownership from the observed return and the consuming handshake.

The concrete specialization calls the same `noise_nk::generate_keypair` and `noise_nk::Handshake::responder` used by the ordinary service adapter. Its constructor consumes the same private value and recomputes the public key with the Noise primitive. For the actual retained `noise_nk::Channel`, the proof recovers an originating private value whose modeled public key is the client's approved key. It also identifies first-record sealing and opening with the channel's respective retained keys, nonce zero and empty associated data. The private value is a proof witness and has no public accessor. X25519, SHA and AEAD primitives retain their supplied contracts. [Concrete channel](noise.rs) · [Service adapter](../../tee/src/channel.rs) · [Noise key generation](../../tee/src/noise.rs)

A deployment still has to supply a restricted issuer, trustworthy measurement and signer coverage, genuine challenge timing, and a faithful relation between the supplied client observation and its actual peer. A law for concurrent transport schedules is a separate premise. An approval-bit quota alone covers stopped and earlier returns as well as retained transports. Quantitative bounds on those two alternatives are required to infer a quota of completed current handshakes. Mapping the candidate's issuer implementation to the production NSM and secret-handling contracts remains external.

## Replay

Run in a complete checkout with the pinned offline toolchain.

```sh
source scripts/env.sh
python proof/fresh-issuer-responder/check.py > /tmp/fresh-issuer-responder.json
cmp /tmp/fresh-issuer-responder.json proof/fresh-issuer-responder/evidence.json
```

The strict single-thread join checks the entire production boundary, both reused articles and the concrete adapter. The compiled public fixtures compare the original generic measured responder and its monitored specialization under the same fixture challenge and configuration across three key/context pairs, including repeated public keys in separate epochs, every bounded input and output cut, denied and unsuccessful operations, an unrelated first flight, and failed flushes. The 1,002 pairs use deliberately invalid public marker documents. The signed-client result is a general theorem conditional on the actual verifier contracts. [Vectors](vectors.rs) · [Checker](check.py) · [Portable evidence](evidence.json)
