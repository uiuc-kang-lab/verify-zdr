# Which connection carried the service request and receipt?

On the ordinary successful Linux `accept4` path, both selected ARM64 service binaries use the accepted descriptor for the first two challenge reads, the offer writes, the handshake, the incoming application request, the encrypted response and the incoming receipt. The descriptor is traced through the worker’s own borrow and stack slots. No equality between independently labeled socket events is supplied to the proof. [Machine checker](check_accepted_socket.py) · [Selected symbols](accepted-socket-layout.json) · [Source worker](../../tee/nitro/src/bin/service.rs)

## From the listener to the frame calls

The native listener requests Linux syscall 242 with the borrowed listener descriptor, a 16-byte address buffer and `SOCK_CLOEXEC`. On an ordinary nonnegative result, musl returns that descriptor and the Vsock wrapper stores it at offset 4 of its success object. The outer worker copies it into its stream slot at SP + `0x10298` and its separate cancellation descriptor at SP + `0x1029c`. Its intervening close receives the old listener. The worker calls the service with X0 pointing to the stream slot. A failed tagged accept cannot reach that call. The existing lifecycle result identifies the controlling worker and the unique accept and service call sites. [Lifecycle proof](../machine/lifecycle/README.md)

The inner service saves that pointer in its own SP + `0x138` slot. The checker tracks the pointer through 279 instructions on local normal-return paths to the final receipt call, including both challenge-read loops. It checks all explicit store addresses and the targets of 26 intervening calls. It also examines all normal-return paths through the checked reader/writer and concrete Vsock borrowing helpers. The important application cutpoints are as follows.

| Call site | Service operation | Connection argument |
| --- | --- | --- |
| `0xb05c8c` | Read the encrypted request frame | X1 contains the stream pointer |
| `0xb05d28` | Write the encrypted response frame | X0 contains that same pointer |
| `0xb05d6c` | Read the 32-byte receipt frame | X1 contains that same pointer |

The earlier response-frame certificate supplies the Linux `sendto` number, flags, progress count, interruption retry and framed-suffix induction. Its worker-slot parameter is now tied to this invocation’s accepted connection. The checker rebinds those instruction regions and their recorded source inputs. The law relating an OS return count to accepted bytes remains the Linux stream contract. [Frame and socket instruction proof](RESPONSE-FRAME.md) · [Stream contract](../../tee/boundary/STREAM.md)

## Observed packet exchange

The QEMU guest invokes the original linked `VsockListener::accept`, service frame reader, and service frame writer on two CPU profiles for each ELF. Two live AF_UNIX listeners each have an independently connected peer. The guest chooses one listener and closes it after accept. Its peer sends an independently formed 35-byte ChaCha20-Poly1305 request carrying an application ID and body. On an ordinary complete response, the peer computes the SHA-256 of the ciphertext it actually read, then sends that digest in a 32-byte frame. The fixture compares the original reader’s returned request and receipt bytes and the actual peer’s received bytes. The second peer receives zero bytes.

The constrained runs use a nonblocking accepted socket with a small send buffer. The real Linux return sequence in the recorded environment was 4 bytes of header, 2,240 bytes of ciphertext, then `EAGAIN`. The peer received the corresponding 2,244-byte prefix of the 61,470-byte frame. The guest stopped at that failure. The evidence records the chosen listener and accepted descriptor, the ordered syscall kinds, requested and returned byte counts, actual wire hashes and absence of a subsequent receipt read. The checks allow a different positive short-write length on a different host. [Guest](accepted_socket_fixture.S) · [Peer and trace validation](accepted_socket_vectors.py) · [Qualification results](accepted-socket-evidence.json)

The fixture uses the original linked functions on Linux stream sockets and supplies synthetic public test records. It does not start a Nitro enclave or run an intervening model inference. The static argument covers the enclosing service code under the AArch64 ABI, nonwrapping private stack/heap geometry, ordinary callee returns with their stated destination and mutable-borrow frames, and Rust’s nonreturning allocation/panic paths. The accepted descriptor must stay owned by this worker. The proof excludes a concurrent close or descriptor replacement, syscall fallback and cancellation of the ordinary accept. It identifies a local service endpoint. Identifying a particular remote honest client, generating its CryptoVerif event, and constructing its deployment distribution remain separate obligations. [Public causal scheduler](../noise-packets/CAUSAL-RECEIPT-DRIVER.md) · [Forward origin](FORWARD-REQUEST-ORIGIN.md)

The checker requires Capstone, Python cryptography, an AArch64-capable Clang/LLD and QEMU user mode. The live fixtures need permission to bind temporary local AF_UNIX listeners.

```sh
python proof/model-decoder/check_accepted_socket.py /path/to/original/nitro-service /path/to/framed/nitro-service \
    --clang clang --lld ld.lld --qemu qemu-aarch64
```
