# Public header scheduling for the experimental padded format

The simulator can compute the entire four-byte, big-endian outer ciphertext length as soon as it knows the public direction, padded format version and negotiated body limit. The request length is the request body limit plus 29. The response length is the response body limit plus 30. Records with different private lengths or response status codes produce identical header bytes whenever the direction and public limit agree.

| Direction | Original record overhead | Padded plaintext length | Ciphertext length at body limit 61,440 |
|---|---:|---:|---:|
| Request | 9 | 4 + 9 + request limit | 61,469 |
| Response | 10 | 4 + 10 + response limit | 61,470 |

The plaintext starts with a four-byte original-record length, followed by the unchanged record and enough zeroes to fill its direction-specific capacity. The equations assume authenticated encryption adds a sixteen-byte tag. The experimental `encode_with_header` computes the public header before invoking the actual experimental encoder, and proves its decoded value equals the returned plaintext length plus sixteen. It accepts every admitted original request and every admitted response bound to its expected ID. The proof explicitly constructs empty requests, successful empty responses and empty responses for each canonical error status.

The scheduler theorem covers reads at every legal byte offset and cut, including splits across the third and fourth header bytes. A finite adaptive policy may select a different addressed record, role or cut after each prior observation, or stop early. Given the same public progress, its entire header history agrees for all admitted private records. A missing read and a reached zero-byte read remain distinct. This establishes the byte values a simulator can return at each header deadline. Publication, stop and progress probabilities, ciphertext contents, timing and deployment behavior require their own evidence.

The experiment retains negotiated body limits of 1 through 61,440. The four-byte envelope increases the largest response beyond the current 61,466-byte ciphertext ceiling. Deployment would require both endpoints to negotiate the new format and accept its revised bounds. Production code is unchanged by this proof.

Replay from the repository root inside the pinned verifier environment.

```sh
python3 -B proof/padded-header-scheduling/check.py
```

The negative controls remove the inner length from request sizing, reuse request overhead for responses, size padding from the secret length, and turn an absent read into a reached empty read.
