# Stock CLI operands for padded traffic

For a public request-body limit from 8 through 61,440, the experimental sender's alternate plaintext wraps a request with the stock CLI's eight-byte zero ID and body `5a 4e 52 31 00 00 00 01`. The four ASCII bytes spell `ZNR1`, the next four encode one token, and the prompt after them is valid empty UTF-8. For a response-body limit from 1 through 61,440, the alternate wraps a successful empty response addressed to the same ID.

The executable builds each alternate using only the public direction and cap, before reading the original. It invokes the existing padded encoder and decoder, the stock request and response validators, and `records::inference_tokens`. The proof establishes agreement with a total length-only packet-game dummy and equality of the zero strings for both encoded operands. The generic zero-body specialization remains available, including at request caps below eight, where this stock inference envelope cannot fit.

The native replay uses the repository's actual stock `decode_request` function, including its UTF-8 check. It reads an empty prompt with a one-token budget at request caps 8 and 61,440. At response caps 1 and 61,440 the validator accepts the dummy's empty success status even when the original is a canonical error. The negative controls change the expected token budget and the client's retained ID.

The stock parser can accept the dummy while the checked producer still returns a different completion or different bytes from the original request. The producer invokes the model with the parsed budget and a cancellation callback. A complete call requires an authorized output under the selected weights, and cancellation follows the observed poll result. An end-to-end simulation must account for these stops, public progress and resource usage, and must deliver the original private status and output where the ideal functionality promises them. A successful empty dummy response cannot substitute for that private result. [Producer implementation](../../tee/producer/src/lib.rs) · [Stock client output](../../tee/nitro/src/bin/client.rs)

Run the pinned verifier and native parser fixture from the repository root.

```sh
python3 -B proof/padded-stock-operands/check.py /graph/applications/exports
```
