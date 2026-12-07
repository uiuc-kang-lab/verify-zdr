# Approval from the signed policy bytes

The standard deployment packager writes a 675-byte client policy. The host verifier in this directory takes that file, a challenge, a verification time and an offer. It obtains all three PCRs and the executable, model and tokenizer digests directly from the supplied bytes. On approval it returns the same JSON receipt format as the existing public-offer tool.

The [executable proof](packaged.rs) establishes both directions for policy decoding. Every accepted file is the exact standard encoding of its six recovered values and each PCR contains a nonzero byte. Every file of that form decodes successfully. The version and model size in the file must match the supported deployment. The decoder checks all bytes, including field names, punctuation and the final newline. Changes to digest characters can describe a different valid identity. A challenge-bound approval must match that identity.

The [wire proof](../release-policy-wire/README.md) establishes that the encoding uniquely identifies its fields. The [policy conversion proof](../offer-policy-fields/README.md) establishes the binary field order, PCR measurement preimage and channel configuration. The [approval proof](../offer-qualification/README.md) ties these values, the original signed COSE document, the challenge and the responder key to one call at the requested time under the embedded AWS root. If the digest of an independently authenticated policy matches the approved file, the proof gives that policy’s claim witness or two distinct policy byte strings with the same SHA-256 digest. The positive result remains conditional on the stated native cryptographic and build contracts.

## Use with release qualification

From the repository root, with the pinned tools and populated offline Cargo registry, build on the trusted review host.

```sh
source scripts/env.sh
python3 proof/packaged-offer/build_helper.py build --output /trusted/bin/verify-packaged-offer
```

Use the resulting executable as `--offer-verifier` with the normal [capture or replay procedure](../../tee/RELEASE.md#archive-a-separately-issued-public-nitro-offer). An independently authenticated digest for the build can be supplied as `--expected-verifier-sha256`. The portable proof identifies source and verified modules. The build command reports the actual local executable digest for the operator’s build record.

The release report field `packaged_policy_bytes_match` compares the actual authenticated policy bytes with the standard packager’s representation of the selected manifest and measurements. The existing public-offer helper also supports valid policies written in other JSON representations. Those files can follow the existing decoded-policy proof. A match identifies the scope of the byte-level theorem. Establishing which verifier executable an observer ran requires its trusted build identity.

## Replay

```sh
source scripts/env.sh
python3 proof/packaged-offer/check.py > /tmp/packaged-offer-proof.json
cmp /tmp/packaged-offer-proof.json proof/packaged-offer/evidence.json
```

The joint checker verifies the boundary crate and targeted proof mutations, builds the host program and exercises its public interface. It compares the decoded values with the original Rust configuration path for a policy emitted by the normal packager. It rechecks the original certificate path and signature of the public AWS sample and confirms the service rejects that sample’s document. A deployment needs its own operator-signed release, approved client, trusted clock and fresh challenge-bound offer.
