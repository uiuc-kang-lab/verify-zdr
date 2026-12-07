# From a signed Nitro offer to an authorized client output

The theorem follows two successful source executions. The client verifies the offer against its packaged policy, finishes its Noise handshake, authenticates a response with the expected request ID and flushes a receipt before authorizing bytes for stdout. The service issues its original offer, opens a request, runs the handler once, seals its selected result and verifies a receipt. When the stream segments agree byte for byte in each direction, the theorem establishes all of the following.

- The client approved the service's deployment and its offer bound to that same challenge. The two selected transports have the same session and both handshake flights.
- The client's request body is exactly the handler input. The bytes authorized for stdout are exactly the prefix selected by the completion of that invocation.
- The receipt the service accepted is the client's digest of the ciphertext carrying that result.

The earlier duplex theorem required agreement of the peer seal/open operations at the reached ciphertexts. The revised theorem derives the opposite directional keys from the client that actually approved the offer and the service that issued it. It follows the client's receive operation across its intervening request send. The remaining primitive premises are Diffie–Hellman agreement, correct opening of a freshly sealed application record at counter zero, and agreement of client and service digests on the deployment and its nonce/key binding. The checked source traces select SHA-256 and the Noise primitive adapter. Attestation still depends on the configured root, clock and cryptographic authority contracts. [Key agreement step](agree.rs.in) · [Earlier duplex theorem](../duplex-application-response/README.md)

The result covers completed calls and matched stream segments. Authenticating a response and flushing its receipt precede the client's output authorization. A service waiting on a partial receipt read or a client interrupted during its later stdout write needs the corresponding stopped-execution analysis. The theorem supplies an integrity and provenance result for those completed executions. A real-versus-ideal privacy bound also needs the distribution and cost of public observations, including lengths available at the response submission deadline. [Current V2 target](../../assurance/security-experiment-v2.md)

Run the checker in the pinned proof environment after staging the provider graph described in the V2 assurance document.

```sh
source scripts/env.sh
python3 -B proof/attested-duplex-keys/check_keys.py /qual/run2/applications/admission/registered/owned/src > /tmp/attested-duplex.json
cmp /tmp/attested-duplex.json proof/attested-duplex-keys/evidence.json
```

The checker reconstructs the earlier attested proof from its Git revision, validates its staged module hashes, substitutes the revised Nitro document parser and signed-field proof, then verifies the combined crate. This retains support for the break-terminated outer document seen on the development enclave. The checker also inspects the native client and service paths used to select the handshake and receipt hash. [Qualification](check_keys.py)

The [numerical variant](numerical.py) derives correct opening on these two packet exchanges from the RFC 8439 first-packet theorem. Its four implementation premises concern the actual client's send and receive and the actual service's receive and send. Removing either receiving interpretation breaks the proof. Proving the native cryptographic provider implements these numerical operations on all executions remains an implementation obligation. Run the same command above with `numerical.py` in place of `check_keys.py` and compare with the [numerical receipt](numerical-evidence.json).
