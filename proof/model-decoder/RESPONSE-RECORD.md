# From a chat return to the response plaintext

On the two recorded ARM64 services, an admitted request reserves ten bytes before the chat output slice. The return from chat selects the completion passed to the linked response encoder. The source contract describes which plaintext the server may hand to its one-use Noise transport. [Production response relation](../../tee/boundary/src/composition.rs) · [Producer](../../tee/producer/src/lib.rs) · [Native chat result](TEXT-DECODE.md)

| Chat or handler result | Status byte at offset 9 | Plaintext length |
| --- | ---: | ---: |
| Completed, with byte count `n` within capacity | 0 | `10 + n` |
| Rejected or chat error | 1 | 10 |
| Cancelled | 2 | 10 |
| Failed or completed count above capacity | 3 | 10 |

The joint checker requires the greedy-text and native chat certificates to agree with this call site and its completion, cancellation and error records. On success with an admitted encoded prompt, the body is consequently the bounded rendering of the model's actual greedy prefix. [Greedy text theorem](GREEDY-TEXT.md)

The native encoder writes message type 2, all eight request ID bytes in order, and the status. On success, the body is the first `n` bytes of the actual chat output. The unused tail stays outside the plaintext. Each error path clears the complete response allocation before writing the header. A separate arbitrary-offset check interprets the actual stores and the native zero-fill call in their instruction order. It proves the value of every byte in the allocation for all four completion variants and an oversized successful count. The encoder marks the gate terminal and restores the caller's stack and saved registers. [Symbolic checks and instruction mutations](check_response_record.py) · [Linked zero-fill contract](GENERATION-CLEANUP.md)

The post-encoder caller passes precisely this record pointer and returned length to the selected channel's encryption callback, with nonce zero, empty associated data and the original ciphertext buffer. The checked route marks the channel used and reads the cipher object and two callback addresses from its actual table. Already-used and disabled states take an error path before encryption. On callback return the caller passes the linked 32-byte zero constant to the key-setting callback. A ciphertext length equal to the plaintext length plus 16 reaches the success record. A different length goes to the native assertion path. Correct cipher behavior, actual key erasure by that callback, assertion handling, network delivery and client acceptance have separate obligations. [Channel source](../../tee/boundary/src/noise_nk.rs) · [Replay evidence](response-record-evidence.json)

The worker passes the returned ciphertext to its linked frame writer. The writer emits the four-byte length and ciphertext through the Linux socket ABI, subject to the stream and scheduling premises. [Outbound frame and syscall proof](RESPONSE-FRAME.md)

## Replay and assumptions

The machine replay checked 71 implications and the reachability of 19 paths per ELF. Eight instruction mutations produced semantic counterexamples per image. A second fixture entered the original record encoder 308 times on each of two QEMU CPUs per image. It compares the return length, gate and guards, and every byte of the response allocation with an independent construction. All 1,232 invocations matched, including zero capacity, 61,440-byte capacity, exact fit, one byte too large and the maximum unsigned count. [Case generator](response_record_vectors.py) · [Native fixture](response_record_fixture.S)

The normal-return proof assumes valid, nonwrapping, separated allocations and stack, an immutable request with at least nine bytes, a running gate on encoder entry, and the service admission bounds. The format permits a body of 0 through 61,440 bytes. Intervening callees must return with the ordinary ABI and respect their borrowed memory, including preservation of the response when installing a key. The transport proof stops at the dynamically selected callbacks and their documented return boundary.

```sh
python3 proof/model-decoder/check_response_record.py /path/to/nitro-service --controls
python3 proof/model-decoder/response_record_vectors.py /path/to/nitro-service --clang clang --lld ld.lld --qemu qemu-aarch64
```
