# Successful service request opens before a response exists

The checked entry point `service_request_open_prefix::serve` returns a `Retained` capability that holds the ordinary `ServiceReturn` together with the proof-only observation of its own request decryption. A successful open remains visible if record validation fails or the subsequent response seal fails. The observation identifies the pre-open transport, framed input ciphertext, exact plaintext prefix returned by the open, and input position immediately after the request frame. [Proof](open.rs) · [Source staging](stage.py)

## How the observation is established

`composition::serve` performs one transport open. A successful call adds exactly its returned plaintext prefix to the transport's receive log. An unsuccessful call leaves the log unchanged. The subsequent seal preserves that log. The strengthened `transition` contract records this fact on all returns. It also shows that the handler runs exactly when the successful plaintext fills the destination and passes the request grammar. On a handler call, its input is the bytes following the nine-byte record header, and its result is permitted by the original handler.

`effects::serve_retaining` samples the transport immediately before and after that same composition call. The `coherent` contract equates presence of the retained opening with growth of the sampled receive log. The service starts with an empty observation, so an early framing, admission or handshake exit cannot inherit another call's open. `interrupted_service_response::serve_retaining` returns the original service capability and this observation together. [Ordinary composition source](../../tee/boundary/src/composition.rs) · [Service capability](../interrupted-service-response/wrapper.rs)

The input captured at the open is the original service input history followed by its challenge, first handshake flight and request frame. With two service emissions, that position is the final read position and the return carries a channel error. With three emissions, `same_response` identifies both records as the same request for every linked response witness, even when the response write or receipt later fails. The proof compares the service’s own read history. Client and service traffic can be observed independently.

For the selected concrete Noise channel, `numerical` gives the RFC 8439 first-record open under the actual service receive key. It requires the provider's reached numerical interpretation. `paired_record` takes a valid source handshake pair and the correspondence of this local receive slot with its server member. It yields the existing `active_record_exchange::opened` evidence under the paired client send key. The numerical plaintext length also shows that handler admission on this path is exactly request-grammar validity. Authentic association of the selected pair and universal native provider agreement remain external interfaces. [First-record proof](../active-record-exchange/README.md)

## Replay

```sh
source scripts/env.sh
python3 -B proof/service-request-open-prefix/check.py --check
```

The checker validates the complete predecessor stage, compares all ordinary operations in the service and wrapper, and verifies the extended crate with one Verus worker. The erasure comparison inlines the local composition result before its unchanged match and strips the added reference to the proof-only output from the wrapper call. The ordinary production composition function and its staged counterpart have identical optimized MIR after normalizing the spelling of the standard library’s `Result` type.

Local tests run the production composition operation against a recording transport and handler on five outcomes on each build. They cover transport rejection, a short successful open, a full invalid record, a successful handler followed by seal failure, and a sealed response. The transport supplies fixed public bytes. These tests exercise local source transitions. [Tests](vectors.rs) · [Checker](check.py)
