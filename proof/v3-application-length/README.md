# Application-level V3 response-length disclosure

The verifier rebuilds the registered comparison application and adds a private issuance bit to each authenticated order. The bit starts clear. The two new activations use the same session table, handler and raw response call as the original application.

- `prepare_v3` checks the public context, attempt and socket. For a due order it runs the existing private handler through `prepare_response`, parks the encoded record, and returns its total plaintext byte count. The handler's recorded invocation, certified request grant and immutable result all refer to the same order. The raw transcript stays unchanged. Preparing again on that order produces no event.
- `submit_v3` checks the live issuance, address and public count. An incorrect proposal leaves the state unchanged. An accepted proposal deducts the ten protocol bytes and passes that body size to the existing comparison submission. This consumes the parked record even when the transport returns a silent or unsuccessful outcome. A published response has the disclosed count plus the 16-byte authentication tag.
- Both activations preserve releases on all other sockets. The bytes in the proof-only `v3_parked` projection connect the event to its private origin. The executable notice contains the public address and count.

Use the registered response-token continuity graph with the pinned Verus environment. The checker authenticates the graph's source tree and compiler exports, verifies the entire augmented crate, compiles it, and checks the mutations listed in the evidence. The optional export directory retains the qualified Verus and Rust libraries for downstream proofs.

```sh
python3 -B proof/v3-application-length/check_application_length.py "$CONTINUITY_GRAPH" --exports "$V3_EXPORTS"
```

The proof covers these V3 activations on valid application state. A full application theorem still needs the game-level simulator and resource accounting, provider assumptions and release-binary correspondence. Its scope assumes a public context, attempt and socket uniquely identify the live request, as required by the V3 addressing convention. The application model's existing protected operations are assumed to be dispatched through their designated experiment interfaces.
