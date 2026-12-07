# When does the receiving relay know the third request-header byte?

For an encoded request body of length `b`, the original client writes a four-byte header for a ciphertext of length `b + 25`. Its third byte is `floor((b + 25) / 256)`. Both retained, locally signed reference offers specify a 16,392-byte request limit and a 61,440-byte response limit. On an associated, drained TCP connection carrying only this request, the relay may know the number of bytes already consumed and the kernel receive-queue occupancy. The sum counts the frame bytes that have arrived. [Source framing theorem](../causal-ideal-submission/README.md) · [Checked classifier](queue.rs)

The classifier computes the exact interval of body sizes compatible with those two counters and the approved bounds. It returns a byte if every compatible body has that third byte. Otherwise it waits. A separately established full-arrival condition fixes the total to `b + 29` and permits an exact answer. Even without that condition, once 16,388 frame bytes have arrived the third byte must be 64 for this policy. At 16,387 arrivals both 63 and 64 are possible. Only at the maximum of 16,421 arrivals do the counts alone force the entire largest frame. At the other end, 37 arrivals can be the entire shortest frame or just part of a longer frame. A send return on the trusted client does not prove delivery to the relay.

## Selected ARM64 client and receiving socket

The fixture supplies public keys and coins at the existing post-approval Ready boundary, completes the original client Noise handshake, then passes public prompts to the linked `protocol::encode_request` and `protocol::request` functions. The wrapper performs its own allocations and calls the original encryption, socket writes, response opening and receipt code. An independent ChaCha20-Poly1305 calculation checks the full request and final receipt. The fixture records whether the wrapper returns success. [Selected client operations](../native-client-record-sites/README.md) · [Native fixture](client.S)

Each of five public prompt sizes ran on two QEMU CPU configurations and three schedules. The ordinary schedule runs freely. The other two hold the client at the same instruction boundaries and take the third header byte either before the payload send or after its arrival. The relay performs real reads on an IPv4 loopback TCP connection and samples `FIONREAD` on its own socket. At the early cut it has consumed two zero bytes and has two bytes queued for all five inputs. At the later cut the queue includes the entire ciphertext. The harness uses the known public test vector to verify that full arrival has occurred. A deployed classifier would need its own justified stopping rule. The QEMU observation records the trusted encoder, allocator and send size arguments separately. Only the relay counts, approved bounds and explicit complete-arrival input reach the classifier. [Observation code](probe.py) · [Receipt](evidence.json)

| Public prompt bytes | Encoded body | Ciphertext | Third header byte |
| ---: | ---: | ---: | ---: |
| 0 | 8 | 33 | 0 |
| 222 | 230 | 255 | 0 |
| 223 | 231 | 256 | 1 |
| 224 | 232 | 257 | 1 |
| 16,384 | 16,392 | 16,417 | 64 |

At the early cut the relay can read the third header byte directly. Its counts alone cannot predict that byte. Queue occupancy caused by the actual client send cannot serve as an earlier input for simulating that send. Delaying the relay read changes the observed queue and may change the schedule offered to the environment. Applying the positive result to a deployment requires the addressed socket, a known drained handshake, ordered receive accounting and the applicable arrival evidence before the byte is due. The general theorem still needs the joint timing, access and resource law and an admissible responder. These executions use public post-approval test inputs and establish no measured Nitro approval rate or native probability distribution.

## Replay

Use the selected ARM64 client, the pinned clang, LLD, QEMU, Verus and its solver, and the Python dependencies of the native client record checker. Loopback TCP and a temporary local Unix observation socket are required.

```sh
source scripts/env.sh
python3 -B proof/native-request-queue/check.py --client "$NITRO_CLIENT" \
    --clang "$AARCH64_CLANG" --lld "$RUST_LLD" --qemu "$QEMU_AARCH64" --check
```
