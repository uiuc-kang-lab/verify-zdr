# Packaged-offer verifier for the fixed-cap candidate

Build the verifier on the trusted observer’s platform. Its expected configuration is compiled from the padded ARM64 candidate’s preimage staging function. The operator independently selects the canonical 675-byte package policy, the verifier executable and their SHA-256 digests. The offer cannot select the domain. The native path retains the original embedded AWS root, COSE signature and certificate checks, requested time, challenge, exact package fields and Noise initiation. [Native builder](build.py) · [Checked entry](domain.rs) · [Candidate profile](../padded-profile-binding/README.md)

At the selected request and response caps of 16,392 and 61,440 bytes the padded configuration digest is `eb99358663ba7e8e57740a918ed808a601b0ae115533b118ce34e8b8ab151eb7`. The original and framed release profiles use `8a97e07106ba1940c73ef83196df2fd46027ad21de00b7ccf4154c243ef39075`. The package’s service ELF and PCRs also identify the release. The proof qualifies the current COSE parser and the padded preimage together with the packaged decoder. Replacing the preimage with the original domain or replacing the caller’s challenge causes verification to fail. [Formal evidence](evidence.json)

From a checkout with the pinned toolchain and offline Cargo cache, source `scripts/env.sh`, then run:

```sh
python3 -B proof/padded-packaged-offer/build.py test
python3 -B proof/padded-packaged-offer/build.py build --output /absolute/path/verify-padded-offer
python3 -B proof/padded-packaged-offer/check.py
python3 -B tee/release/test_padded_qualification.py
```

The recorded helper is an x86-64 GNU/Linux binary built and tested in the local `sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98` toolchain image. Its libc requires GLIBC_2.38. The audit host has an older libc, so run the adapter and its pinned helper together in that image or build and independently pin a helper for the observer’s platform.

The native regression compares the packaged policy decoder with the candidate’s ordinary Rust configuration decoder, checks the expected fourth field, and exercises malformed policies and CLI inputs. It verifies the archived AWS sample signature separately and checks that the public helper rejects that sample as service evidence. A fresh successful hardware attestation for the padded service requires its own measured EIF. [Native evidence](native-evidence.json)

The offline adapter requires explicit `--service-profile padded`, independently pinned verifier and policy digests, the expected challenge, verification time and unframed offer. Its optional `--capture` accepts seven ordered, length-prefixed public messages. It checks the challenge, the offer, the fixed 16,421- and 61,470-byte ciphertext payloads, the SHA-256 receipt of the complete response payload and end of input. This byte stream carries no authenticated observer or timing information. The adapter returns a public offer result and optional frame lengths. Production witness qualification still needs approval and evidence for the padded release package, client, EIF and capture. [CLI](../../tee/release/padded_qualification.py) · [Crossed-profile tests](../../tee/release/test_padded_qualification.py)

## Signing history of the received report

For the fixed-cap verifier, an approved offer carries a witness for the actual challenge, responder key, verification second and deployment. With a monitored root and a well-formed signing history, Verus follows this witness through the certificate chain. Either the chain has a first unexplained check or delegation to an unenrolled key, or a prior signing input under the report's leaf key explains the report. A certificate input cannot explain the report because its signed DER and the COSE signing message have different initial octets. The history explicitly permits other signing oracles under the same key. [Proof](issuance.rs) · [Chain and enrollment conditions](../offer-signing-history/README.md)

For every matching prior report issuance, the approved envelope contains exactly its four original protected bytes and its entire original signed payload. The canonical signing-message length determines the payload length across both CBOR length-width transitions. This lets the proof recover the exact payload suffix and the protected bytes from the signed message. It needs neither equality of the envelope encodings nor equality of the signatures. If another signing oracle received that exact message, the proof preserves that alternative.

The issuance row carries its epoch as supplied by the signing history. Physical attribution requires a faithful history, coverage of every signing oracle, and evidence linking the applicable issuance to the responder epoch. Repeated signings of identical fields can yield multiple matching rows. The ARM64 socket proof identifies the bytes entering the envelope parser. Applying the source acceptance witness to that invocation also requires the native parsing and cryptographic correspondences. [ARM64 parser input](../padded-client-socket-binding/README.md#from-the-socket-to-the-attestation-parser)

Replay the composition with the pinned toolchain. The checker verifies the padded approval sources together with the signed-message and certificate-history proofs.

```sh
source scripts/env.sh
python3 -B proof/padded-packaged-offer/issuance.py > /tmp/padded-report.json
cmp /tmp/padded-report.json proof/padded-packaged-offer/issuance-evidence.json
```

## Mapping a signed report to a Nitro launch

The verified observer decodes the received offer and COSE envelope with the existing parsers, then returns the original UTF-8 bytes of the signed payload's `module_id`. It accepts every valid document in the supported grammar. All valid parses of that payload give the same identifier, including when the top-level map uses the supported break terminator. The release client's approval result omits this field. An observer with the received offer can recover it after approval. For a report row that explains that approval, a different registered epoch can match only if two registration rows assign the same signed ID to distinct epochs. This conclusion requires the issuer-to-registration association. [Observer and registry theorem](module_id.rs)

For the three predeclared historical two-token sessions, the pinned ARM64 verifier replayed offer approval at the recorded time on the archived challenge and policy. The observer then extracted the module ID from those same offer bytes. In each case it matched the launch ID recorded independently by Nitro CLI, including the EC2 instance component. For these records the enclave component is 16 hexadecimal digits in the signed field and has its leading zero omitted in the launch record. All six cross-launch comparisons failed. The archive uses the earlier development profile with an x86 Nitro service. These observations identify each enclave launch within that campaign. They supply no mapping to a padded worker or one-use Noise session inside the enclave. [Historical campaign](../v2-arm64/two-token-campaign.md) · [Replay](module_campaign.py) · [Three-by-three comparison](module-campaign.json)

```sh
source scripts/env.sh
python3 -B proof/padded-packaged-offer/module_campaign.py \
  target/v2-arm64/two-token/campaign-2d1b2ec \
  target/v2-arm64/cargo/aarch64-unknown-linux-musl/release/verify-packaged-offer \
  target/v2-arm64/public/client-policy.json --emulator qemu-aarch64
```
