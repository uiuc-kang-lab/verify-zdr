# Borrowed P-384 keys at the offer caller

The selected ARM64 client carries the key pointer and width returned by its certificate verifier to the COSE signature verifier. This holds for both SEC 1 P-384 widths admitted by the source policy, 49 bytes for a compressed point and 97 bytes for an uncompressed point. The signature verifier also receives the original 96-byte signature at the end of the received document and the exact 48 bytes returned by the signing digest operation. The caller keeps the offer buffer unchanged from the completed modeled frame read through the handoff. [Source key encodings](../../tee/boundary/src/p384_signature.rs) · [Caller checker](check.py)

For each width, the checker replays the original ARM64 caller from its entry through the signature call at `0x3831a8`. Under the matching policy and approval premises, a true verifier result reaches the existing first-flight entry. A false verifier result reaches the authentication rejection branch. Both execution paths check the public offer arguments, canonical COSE slice locations, borrowed key and length, signature bytes and digest. The successor proof establishes which OpenSSL outcomes produce the corresponding Boolean. [Pinned caller and premises](../client-approval/README.md) · [Signature verifier and callback](../client-p384-verdict/README.md)

The checker binds the ELF, predecessor evidence, Python checker sources and symbolic runtime. It substitutes a shared point-width parameter at three source locations in memory. Restoring the value 97 must reproduce the pinned predecessor byte for byte. Each width runs both caller paths on the selected ELF. Z3 and Bitwuzla independently find a satisfying concrete witness and discharge the unrestricted caller obligations. The executed addresses, instructions, call summaries and endpoint must match the predecessor. Four in-memory instruction controls per width change the key length, swap the key slice fields, shift the digest, or swap the signature slice fields. [Frozen results](evidence.json)

The certificate-path contract supplies a successfully authenticated point inside the original leaf certificate. The framing, parser, digest, signature, time and ABI assumptions are those of the pinned caller and its separate component proofs. Replay at 49 bytes is symbolic. The archived AWS session exercised an uncompressed point. These results establish a software handoff on one pinned ELF. Deployment trust and genuine Nitro issuance require release evidence.

With the [pinned Triton wheel](../nsm-issuer/request-requirements.txt) installed, replay from the repository root.

```sh
python3 -B proof/client-p384-caller-width/check.py /path/to/nitro-client --check
```

Running the same command without `--check` writes the regenerated JSON to standard output.
