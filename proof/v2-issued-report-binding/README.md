# Binding the client and service through the returned attestation report

A successful issuer call requests a particular 32-byte `user_data` value. This version of the attested application integrity theorem takes one hardware-interface premise on that call. The exact returned document has a valid original envelope and a payload that parses with the requested value. The verifier derives the client's accepted binding from the same document. The original envelope fields have unique byte spans, and the signed payload has a unique parsed report-data value even when the outer document map uses a break terminator.

On completed matched streams the theorem then derives the original Noise endpoints' binding agreement, both directional keys, the selected handler output and its receipt. This removes the earlier theorem's two cross-provider digest-equality premises. Its replacement premise identifies one reached issuer call and its returned report. The real NSM serializer supplies the request's 32 bytes. The device's faithful signing and return, and linkage of that call to the release execution, still require the hardware and deployment assumptions. [Issuer serialization](../nsm-issuer/README.md) · [Numerical application theorem](../attested-duplex-keys/README.md)

The checker reconstructs the numerical theorem, imports the previously checked original-envelope uniqueness proof and verifies the new result with the revised signed-fields decoder. It also checks that dropping the requirement on the issuer's user data breaks the proof. It uses the same registered provider graph and pinned toolchain as the attested application proof.

```sh
source scripts/env.sh
python3 -B proof/v2-issued-report-binding/check.py /graph/applications/admission/registered/owned/src
```
