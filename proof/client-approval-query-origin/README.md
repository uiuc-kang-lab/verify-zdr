# One approval and its actual signature calls

The observed `client::approve` specializes the production generic caller to `Attested<A,N>`. It decodes the original offer, runs its actual configuration and policy checks, calls the Nitro evidence adapter and initiates Noise. The adapter reads the authority clock once and passes the original evidence slice and root to the traced verifier from #354. The ghost log and observation of that clock return flow through this one invocation.

For a successful call, `client_approval_query_origin::occurrence` identifies the actual envelope, parsed claims and certificate profiles from the verifier’s return. Its signature log is the full successful trace on `wire.skip(176)`. The same document supplies the approved PCR measurement digest and report data. The latter equals the binding digest of the caller’s challenge, the original offer’s responder key and its deployment. `client::approval_matches` holds for that offer, challenge and returned approval. The verifier’s witness is attached where the accepted attestation value is constructed, before conversion to client claims.

The original typed release helper projection, `offer_qualification::verify_decoded_observed`, additionally ties this result to its returned receipt, the selected DER root, its supplied verification second, the expected PCR digest and deployment, the responder key and negotiated limits. Its input boundary follows the existing #354 and offer-qualification receipts and starts after JSON-to-policy decoding.

Replay from a configured repository checkout.

```sh
source scripts/env.sh
python3 proof/client-approval-query-origin/check.py > /tmp/approval-query-origin.json
diff -u proof/client-approval-query-origin/evidence.json /tmp/approval-query-origin.json
```

The checker authenticates the #354 crate, compares the six caller and verifier bodies after ghost erasure and verifies their observed routes. It also checks that two explicit standard-library array initialization proof steps preserve the existing parser bodies. The full crate and the semantic mutation controls run locally. The theorem assumes the authority, hash, signature and Noise contracts. Deployment, key ownership, issuer history and operator approval retain their separate proof and evidence requirements.
