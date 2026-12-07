# Caller acquisition of the 65-byte private record

The enrolled caller executes **201 local x86-64 instructions with 41 memory loads and 37 stores**, independent of every bit of the private record, on the following successful public I/O schedule. The trace starts at the argument setup at ELF offset `0x18ec1b`, includes the indirect `StdinLock::read_exact` call at `0x18ec2d`, the EOF probe, and the final call instruction. It ends on entry to `protocol::request` at `0x18daa0`. The solver proves that the request points to the original 64-byte prefix followed by exactly the 65 bytes returned on stdin. [Checked result](private-caller-stdin.json) · [Symbolic replay](check_private_caller_stdin.py)

The starting state has a successfully acquired stdin lock referencing the enrolled standard-library instance and a fresh, empty 8,192-byte input buffer. Code addresses are relative to the ELF base. The public stack frame and the writable stdin allocation must be valid, disjoint, and separate from the ELF, with sufficient space and ordinary ABI alignment. Triton symbolically checks their base addresses, the 64-byte prefix, the 65 payload bytes and the volatile register values at each external return. For every native instruction, the checker proves the next PC and every load or store address equal the recorded public PC or public base plus offset. The external operations enter the trace at their enrolled dynamic relocations under the following contracts.

| Call in order | Contract |
| --- | --- |
| `read(0, buffer, 8192)` | Return 65 and place 65 independent bytes in the buffer |
| `memcpy(frame + 0x140, buffer, 65)` | Copy all 65 bytes and return the destination |
| `read(0, buffer, 8192)` | Return 0 for EOF |
| `memcpy(frame + 0x10, buffer, 0)` | Return the destination with zero bytes copied |

The 201-instruction trace covers the caller ELF and its linked Rust standard library. Dynamic libc instruction sequences, kernel work, retries after an interrupted or short read, and the request routine itself require separate accounting. The fixed public grants and fresh buffer are premises when applying this result to a particular run. Approval and the successful public handshake precede the private read in this caller. [Caller opening check](check_late_caller_order.py)

Run the checker in the repository proof image with the enrolled `private-ingress-client` and the pinned x86-64 Triton module on `PYTHONPATH`.

```sh
python3 -B proof/v3-oblivious-inference/check_private_caller_stdin.py /path/to/private-ingress-client
```

## Loaded memcpy refinement

A fresh public startup of the same pinned caller image resolved its read-only `memcpy@GLIBC_2.14` GOT slot to libc offset `0x172a00`. A loopback peer held the caller at the public connection stage while the parent sampled its mappings. The checker matched the live executable bytes to the pinned libc file, bound the mapped loader, and observed the public vector-copy threshold of 8,192. The path proof applies to this selected implementation for any threshold at least 65. Applying it to a different caller process requires the same resolved target, text and threshold premise. [Loaded caller replay](check_private_caller_memcpy.py) · [Instruction and address traces](private-caller-memcpy.json)

| Copy size | Native instructions through return | Data access |
| ---: | ---: | --- |
| 65 | 20 | Four 32-byte reads and four 32-byte writes, each in offset order 0, 32, 33, 1. One 8-byte threshold read and one return-slot read. |
| 0 | 12 | One return-slot read. |

The four overlapping vectors stay inside the source and destination allocations at every valid alignment. The proof runs both native copies in the stdin replay with the original symbolic payload, nonoverlapping public buffers and an unconstrained public stack base. It checks the returned destination, return address, stack pointer, 64-byte prefix and entire 65-byte input. Together the caller and its two copies retire **233 instructions** through request entry under the stated read grants. The two dynamic `read` provider bodies, kernel execution, scheduling and elapsed time remain outside that count.

To repeat the public selection probe and symbolic proof, bind the enrolled caller to `/caller` and run the following with the checked-out repository mounted at its current absolute path. The container runs without network access beyond loopback.

```sh
image=sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98
docker run --rm --network none --read-only --cap-drop ALL \
  --security-opt no-new-privileges --user 65534:65534 \
  -v "/path/to/private-ingress-client:/caller:ro" -v "$PWD:$PWD:ro" -w "$PWD" \
  -e PYTHONPATH="$PWD/target/v2-arm64/triton" "$image" \
  python3 -B proof/v3-oblivious-inference/check_private_caller_memcpy.py /caller
```

## Complete userspace trace with the two loaded read providers

The two libc `read` calls each take 28 user instructions, including the `syscall` instruction and return. The full path from the caller’s read argument setup to request entry therefore takes **289 user instructions, 70 user-memory loads and 51 user-memory stores**. The observed PC and effective-address schedule is independent of the 65 private bytes. Kernel copies, scheduling, signal handlers and elapsed time are outside the user-mode instruction model. [Composed receipt](private-caller-read.json) · [Native replay and transport check](check_private_caller_read.py)

The first read syscall is instruction 77 in the joined trace. From user-mode resumption after that syscall through the call into `protocol::request`, exactly **212 instructions** remain. The post-handshake opening marker precedes submission of the only data packet. The caller can already be blocked in that syscall at the marker, or it can reach the stdin path later. Consequently this particular stdin segment contributes **212–289 user instructions** after that opening through request entry. Earlier caller work outside the segment requires its own accounting.

The enrolled caller’s read-only relocation at ELF offset `0x4db110` resolved to libc offset `0x103dd0`. A fresh public startup in the pinned image had one thread, a matching live TLS self-pointer, and `__libc_single_threaded == 1`. The probe checked the actual read and cancellation-wrapper text against the pinned libc. Triton permits any cancellation word at `TLS+0x308` on this single-threaded branch and proves the public addresses of the self-pointer and cancellation-word reads. The two calls each reach `syscall` at libc offset `0x8f3a5` with `read(0, buffer, 8192)`. The first successful return writes 65 arbitrary bytes to the buffer and the EOF return writes zero bytes. Composing both instruction traces with the actual memcpy bodies proves the original 64-byte prefix and all 65 private bytes at request entry.

This result assumes the same loaded code and single-thread state at both calls, a valid TLS self-pointer, ordinary disjoint writable buffers, and no signals or cancellation. For any raw Linux syscall error from −4095 to −1 on that provider branch, the wrapper takes 32 instructions, stores the positive error number at the enrolled TLS errno offset (−184), and returns −1. The successful count covers the 65-byte and EOF returns. Error handling or retry by Rust is a separate path.

### Why the two kernel grants are 65 and EOF

The prepared caller control socket is a blocking, connected Linux `AF_UNIX/SOCK_SEQPACKET` socket. The pinned wrapper sends its ready message to the host, consumes the one-byte activation packet, then passes that same socket as fd 0 to the child. The host submits one 65-byte record with a successful packet send, then calls `shutdown(SHUT_WR)`. The post-handshake sender issues the same send and write-side shutdown after the four public flights. The host's separate `SO_PEERCRED` observation obtains the connected peer's identity. The fd used for caller input has `SO_PASSCRED=0`. [Prepared caller](prepared_completion_caller.py) · [Post-handshake sender](late_input_control.py) · [Peer identity check](detached_caller_pmu.py)

Linux sequenced-packet sockets preserve message boundaries and order. An 8,192-byte read accommodates the full 65-byte message. With no other readers, queued data or further writers, the next read observes the peer’s orderly write shutdown and returns zero. A named-socket control independently runs both real sender methods, observes the activation and single 65-byte packet without ancillary data, and checks the two blocking `os.read(0,8192)` calls on the inherited child descriptor. [Linux UNIX sockets](https://man7.org/linux/man-pages/man7/unix.7.html) · [Receive semantics](https://man7.org/linux/man-pages/man2/recv.2.html) · [Socket shutdown](https://man7.org/linux/man-pages/man2/shutdown.2.html)

To replay the full result, run the preceding Docker command with `check_private_caller_read.py` in place of `check_private_caller_memcpy.py`, adding `--tmpfs /tmp:rw,nosuid,nodev,noexec` for the temporary named-socket control. The local debugger reads the register state of its own public probe child. The loopback peer supplies no offer or private input.
