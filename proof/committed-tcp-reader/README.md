# Native second-flight reads from committed TCP queues

Two selected ARM64 clients run on separate IPv4 loopback TCP connections. Each uses its own fixed public Noise handshake inputs. The actual selected original and framed service executables generate the respective responder packets. On each service profile and each QEMU CPU, the checker exercises all 52 proper EOF offsets plus the full 52-byte frame for each connection. A further pair stays live during staggered completion. Across the four profile/CPU combinations, **416 native returns reported partial-input I/O errors and 16 returned complete channels**. [Observation receipt](evidence.json) · [Preceding native fragment proof](../stopped-native-fragment-driver/README.md)

## What the fixture observes

- Before either client starts, the writer sends a chosen prefix of each genuine responder packet to its own loopback connection. The harness checks both directions of each TCP endpoint tuple, distinct sockets, the Linux receive queue length, and every queued byte via a nondestructive `MSG_PEEK`. In the EOF matrix the writer then calls `shutdown(SHUT_WR)` before the clients start. The two prefixes have lengths `i` and `52−i` for every `i` from 0 to 52. Identical four-byte frame headers still belong to different connections.
- Each client emits its real first packet over its inherited socket. The checker matches it to the exact first packet used by that connection’s earlier native responder invocation. It reads each `recvfrom` demand and return count from QEMU’s original syscall trace, including the final zero at every proper EOF offset. The original Rust return discriminant is `(3,2)` on each partial frame.
- The staggered pair starts with two bytes on connection A and seventeen on B. Their original `recvfrom` invocations remain open for two more header bytes and 35 more body bytes respectively. At each observed cut, the trace contains the entered syscall with no return, the endpoint queue is empty, the child is live and its return buffer has no output. B receives its remaining bytes, the writer half-closes B and the original client returns B’s complete channel. A still exhibits its same outstanding read before A receives its own suffix and returns its complete channel.
- On every full frame the actual client return contains the expected two directional keys, peer public key, binding and both 48-byte handshake packets. The checker also derives the transcript hash from those returned packets, binding and peer, and compares it with independent Noise arithmetic. The selected responders separately emit the matching packets and opposite-direction keys. [Fixture](tcp_reader.py) · [Replay checker](check.py)

For partial reads, the direct byte observation is the receiver’s TCP queue **before consumption**. Individual syscall results expose lengths and addresses. The expected byte slice at each return follows from the committed sender bytes, stream order and those counts. The fixture does not dump the partial guest buffer. The full-return comparisons inspect actual bytes returned by the guest.

The fixture starts from a public Ready client and directly invokes the selected responder entry using public deterministic inputs. The observations cover this reader phase, both reference service ELFs and the common client on QEMU Cortex-A53 and Max. They leave deployed socket association, attestation, kernel correctness, arbitrary scheduling and timing distributions as separate obligations. The pending observations concern an entered guest syscall with no observed return at those cuts. Each traced client subsequently returns. Five controls alter only a copy of observed records and check that owner, cursor, EOF and pending checks reject the changes.

## Replay

The Python checker needs the original three pinned ELF files, the project’s native fixture dependencies, AArch64 Clang, Rust LLD, QEMU and local IPv4 loopback socket access. It creates a temporary loopback listener and reclaims all processes and descriptors after each pair. No external network endpoint is used. Large fixture products go into the supplied scratch directory.

```sh
python -B proof/committed-tcp-reader/check.py --check --work "$SCRATCH" \
    --client "$TRUSTED_CLIENT" --original "$ORIGINAL_SERVICE" --framed "$FRAMED_SERVICE" \
    --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64"
```

The optional `--source` selects a full repository for use from a sparse worktree. The receipt stores one common observation matrix and checks all four executions against it. Ephemeral port numbers, process IDs, addresses and timing measurements are excluded from the deterministic receipt.
