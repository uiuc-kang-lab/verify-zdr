# A sealed service response when receipt handling is interrupted

The ordinary server can finish its handler and seal its response even when the subsequent stream write, flush or receipt read fails. The strengthened contract of `effects::serve` records those cases. Its third emission identifies the actual response argument at the write attempt. From any returning report with that third emission one can extract the original responder transport, request ciphertext and opened request, the one added handler call, its output buffer and completion, the selected response plaintext and the sealed ciphertext. The case condition permits a response write that exposed zero bytes. Earlier returns keep the original application's permitted emission and byte-prefix contract. A handler can already have run if the subsequent sealing operation fails before the third emission. [Service proof stage](stage.py) · [Response witness](attempt.rs)

`interrupted_service_response::serve` calls that same checked function exactly once. Its private `ServiceReturn` carries the ordinary report, available through `into_report`, and erased snapshots of the actual stream offsets, successful local flush history and handler states. Every return supplies `valid()`, at most three permitted emissions, and the source's observed output prefix. When `data().events.len()==3`, `response_attempt()` proves that a matching witness satisfies `linked`. This permits a caller to establish that condition independently from the observed network. The server’s input before the receipt is the challenge frame, first Noise flight and encrypted request. Its output before the response is the complete offer and second flight. The witness exposes the exact following response-frame bytes written and the exact raw receipt bytes consumed. [Unconditional wrapper](wrapper.rs)

| Reached return | Response frame | Receipt bytes | Local service result |
| --- | --- | --- | --- |
| WriteStopped | Any prefix, possibly the whole frame; no successful response flush | None | I/O error |
| ReadStopped | Whole frame and successful response flush | Exact failed frame-read suffix, including a malformed length header or short read | Actual read error |
| InvalidReceipt | Whole frame and successful response flush | Complete admitted frame with a short or different payload | Protocol error |
| Confirmed | Whole frame and successful response flush | Complete frame containing the expected digest | Success |

The handshake flushes precede all four cases. A complete frame can already have been written when the flush fails. The original network contract does not distinguish all causes with identical bytes and return codes. Malformed input can contain bytes inconsistent with the sender's expected receipt. In particular, `exchange.receipt` is the mathematical digest of the sealed ciphertext in every case; the code may return before computing it. Only `Confirmed` identifies it with an accepted input. `reference` projects the sealed handler facts into the earlier duplex theorem on explicitly constructed complete frame histories, without asserting those histories actually occurred. [Completed duplex theorem](../duplex-application-response/README.md)

## Verification and reproduction

The checker validates the duplex parent and compares every published staged source before adding the new proof. Its `extend(lib)` also accepts a stage already containing the duplex service, including the owned duplex session. The full combined crate runs under single-threaded Verus with `--no-cheating`. The service function has a local solver budget of 180 units under a crate default of 60. Targeted negative controls check the handler association, partial writes, interrupted receipt bytes, source event count, flush result and digest binding. The checker requires an actual semantic rejection of each edit. It compares the erased service body to production, and the complete optimized Rust MIR of the service, frame read, frame write and emission functions. One printed call is qualified as `offer::encode` after the joined crate registers another encoder. Its source resolution and the entire original offer module are checked. [Checker](check.py) · [Source binding](binding.py) · [MIR and erased replay](runtime.py)

The erased host replay runs the same scenarios through the original function and the opaque wrapper. The cases exercise each of 35 truncated response prefixes, a complete response whose flush returns false, all 36 incomplete receipt prefixes, four malformed or wrong receipts, confirmation, and an early error before any handler invocation. For each response attempt it checks the original handler input, visible output bytes, received byte count, successful flush count and return code. The fixture uses public deterministic provider and transport data to make the branch outcomes reproducible. [Erased scenarios](vectors.rs)

From the repository root with the pinned Rust and Verus packages, run

```sh
source scripts/env.sh
python3 -B proof/interrupted-service-response/check.py --check
```

The proof inherits the stream prefix and primitive contracts, including honest observations of successful local flushes, handler and transport behavior and the server issuance relation. Relay agreement, remote receipt delivery, concrete native cryptography, genuine deployment measurements, hardware disposal and an end-to-end probability bound retain separate evidence requirements. The returning theorem does not guarantee that a blocked, aborted or nonterminating process returns.
