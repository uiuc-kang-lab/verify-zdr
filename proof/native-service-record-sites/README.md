# First-record calls and the receipt decision in the selected ARM64 services

The original and framed service ELFs call Snow's decrypt method at `0xb08044` and encrypt method at `0xb0e364`. Their selected vtable resolves these indirect calls to `0xb41eac` and `0xb42330`. Request opening uses T1, nonce zero and empty associated data. Response sealing uses T2 with the same nonce and associated data. A rejected tag, an authenticated request of the wrong outer type, and a producer returning a failure status reach three different outcomes. The last can produce a genuine encrypted response and a matching receipt. [Control flow](graph.py) · [Native transport inputs](../model-decoder/service_transport_handoff.md)

## Which operations occurred

The replay runs thirteen cases for each service on two QEMU ARM64 CPU profiles. At each native provider entry it reads the original return address, installed key, direction, nonce, associated-data length, input slice, output pointer and capacity. At return it checks the actual cryptographic answer and destination bytes against an independent ChaCha20-Poly1305 calculation. An observation stopped at the provider entry has submitted that operation and has no return. The socket trace counts bytes on the descriptor obtained by the service's actual accept. [Native observer](observe.py) · [Frozen results](evidence.json)

| Stopping point | Request opening | Response sealing | Observable result |
| --- | --- | --- | --- |
| Two header bytes, seven payload bytes after a full header, or a complete 24-byte frame | No call | No call | The worker reports an I/O or length error |
| First decrypt instruction | Submitted | No call | No opening answer yet |
| Rejected tag | Rejected | No call | Crypto error |
| Authenticated record with the wrong outer type | Accepted | No call | Protocol error |
| Valid command stopped at the actual model entry | Accepted | No call | The real handler receives the four original text bytes |
| Invalid producer command stopped at the first encrypt instruction | Accepted | Submitted | The response record encodes producer failure, with the original request ID |
| Response socket write fails | Accepted | Returned | Zero response bytes sent |
| Receipt payload interrupted after five bytes | Accepted | Returned | Thirty response bytes sent, then I/O error |
| Short receipt or wrong 32-byte digest | Accepted | Returned | Gate rejects |
| Matching 32-byte receipt | Accepted | Returned | Gate accepts |

For full receipt cases the checker also reads both comparison arguments at the native call. The worker compares the actual received value with the local hash of the response ciphertext it submitted to the writer.

## Static coverage and assumptions

The static checker follows the post-handshake worker from `0xb05c78` to the receipt/error decisions, through the complete native service routine and its open adapter. It checks the selected vtable and tracks the private result discriminants across their original stores, loads and branches. Unrelated conditionals admit either successor, so the graph overapproximates possible executions. Under ordinary AAPCS64 helper returns and their documented memory effects, the graph requires an accepted opening and a typed request before response encoding and a single seal. Reaching the successful receipt decision also requires the checked seal length, write, receipt read, ciphertext digest and comparison. The compiled producer has a direct status route and a distinct model call. The setup assumes disjoint live buffers and the selected first-record state. Earlier native proofs carry the actual post-Split keys and accepted stream into this boundary. [Accepted request](../model-decoder/accepted-request-evidence.json) · [Receipt proof](../model-decoder/service_receipt.md)

The host fixture supplies public post-handshake keys and a local Unix-domain listener. The linked runner verifies the complete original ELF load segments. QEMU execution breakpoints stop the guest at each requested boundary. The monitor reads registers and memory and ends each run at its designated cut, before destruction of fixture-owned objects. The native executions here cover the status-only response and a valid input reaching the model entry. Completed inference is covered by the separately pinned predecessor runs. Applying these observations to live hardware requires an approved release, the actual handshake, socket association, and complete observation of the intended invocations. [Completed model-answer runs](../model-decoder/interleaved_model_answers_evidence.json)

## Replay

Use Python cryptography and Capstone, a temporary directory for the linked images, and permission to create local Unix-domain sockets.

```sh
python3 -B proof/native-service-record-sites/check.py "$ORIGINAL_ELF" "$FRAMED_ELF" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64" --check
```
