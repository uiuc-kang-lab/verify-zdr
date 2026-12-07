# Signature queries from a Nitro verification attempt

The six executable copies follow one call to `attestation_acceptance::verify` through certificate verification and COSE verification. A ghost observer records each returning P-384 primitive call, including a call that returns false. The immutable point, digest and signature arguments already exist at dispatch. The observer captures the raw preimage at the hash call and appends the full row with the Boolean result when the signature primitive returns. For certificates the signature is the normalized `r || s` decoded from the original DER signature. A rejection by either scalar check never reaches the primitive.

For every returning invocation, its certificate queries are a prefix of the adjacent root-to-leaf links in the original document. Each certificate query uses the issuer's original point and the child's original TBSCertificate byte span. A COSE query can follow only a complete certificate path. It uses the leaf's point, the Signature1 encoding of the original protected header and payload, and the original envelope signature. All calls before the last succeeded. On acceptance all calls succeeded and their exact checks equal `offer_signing_history::calls` for the same profiles and envelope.

Every prefix contains at most 16 certificate calls and one COSE call. Given an interleaving that preserves each invocation's ordered prefix, the theorem bounds the total by 17 signature calls and 32,681 raw message bytes per started invocation. Certificates contribute at most 1,024 bytes per call and COSE contributes at most 16,297. The registry step uses the actual primitive result on that same key, raw message and signature.

The checker compares the six erased bodies with the production Rust bodies, verifies the routes through their observed callees, and checks the forwarding body that captures the exact slice sent to SHA-384. It replays the entire staged Verus crate with `--no-cheating` and runs semantic mutation controls. Run the checker from the repository root.

```sh
source scripts/env.sh
python3 proof/offer-verifier-queries/check.py > /tmp/offer-verifier-queries.json
diff -u proof/offer-verifier-queries/evidence.json /tmp/offer-verifier-queries.json
```

The result counts direct calls made by the checked verifier in prefixes of returning source invocations under the boundary primitive contracts. An outstanding native call in a crashed or permanently blocked invocation has no returned result here. A deployed interleaving, issuer signing history and enrollment, cryptographic advantage, native execution time and operator release identity require separate evidence.
