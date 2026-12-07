# Decoding an adaptively stopped handshake flight

For any 48-byte honest Noise flight, the source reader expects a four-byte length header followed by the 48-byte payload. The stopping rule can inspect every byte already observed before it decides whether to take the next byte. The theorem covers every budget from 0 to 52 and uses the same cutoff as the adaptive observer. [Adaptive reader](../padded-adaptive-read/read.rs) · [Decoder correspondence](flight.rs)

| Total bytes consumed | Source outcome | Guaranteed payload prefix in the caller’s buffer |
| --- | --- | --- |
| 0–3 | I/O error while reading the header | Empty |
| 4–51 | I/O error while reading the payload | The first 0–47 payload bytes, respectively |
| 52 | Success with length 48 | The entire payload |

The equivalence specifies exactly which result and 48-byte buffer satisfy the original source predicate for the chosen prefix. The executable wrapper calls the original `effects::read_frame`. It proves the stated outcome when the socket’s actual read history extends by that prefix, and it preserves the socket’s write history. This treats the adaptive cut as the input made available to the reader. Relating an external scheduler’s byte supply to that cut remains a separate premise. The result applies identically to the first and second flight. [Source decoder](../../tee/boundary/src/effects.rs)

The native replay composes the existing executable cut policy with the source decoder and an input stream that copies all available bytes before reporting exhaustion. It checks the consumed bytes, the header/body read call lengths, the result and untouched suffix of a sentinel-filled buffer. The 33,708 combinations cover every budget and positional stop with additional byte-dependent stops on three different flights. Three proof controls change the success boundary to 51, skip one payload byte, or reduce the decoder's maximum size. [Replay](check.py) · [Qualified evidence](evidence.json)

```sh
python3 -B proof/padded-handshake-read/check.py "$EXPORTS"
```
