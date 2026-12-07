# All final octets of the public native response

For the published first client's 31-byte ciphertext-and-tag prefix, the original ARM64 `Awaiting::finish` takes its accepting branch only for final octet **0x54**. Each of the other 255 octets takes the rejecting branch. Each completed frame invokes the response opener once. The previously recorded EOF at the same one-byte-short cut terminates without opening the frame. These results hold on both named QEMU CPU models. [Measured cases and scope](evidence.json) · [Public rows](rows.py)

| Final input | Watched suffix marks after selecting slot 0 | Opens | Public receipt | Cumulative bytes sent / received |
| --- | --- | ---: | --- | --- |
| 0x54 | 0, 6, 7, 8, 9, 10, 11 | 1 | 36-byte frame | 118 / 88 |
| Any other octet | 0, 6, 7, 8, 9, 10, 12 | 1 | None | 82 / 88 |
| Peer write EOF | 0 | 0 | None | 82 / 87 |

## Which observations were measured

The new socket-free guest calls the client's linked `Awaiting::finish` at `0x385714` for each possible last octet in order. The full client ELF and every mapped segment are checked. Each invocation uses fresh aligned storage, the published session's receive key at Awaiting offset 40, zero request ID, clear one-use flags, the original 61,440-byte response limit, a 32-byte wire slice and a disjoint 16-byte destination. The fixture allocates fresh provider objects with the linked musl allocator and uses the original cipher object vtable. The zero-sized entropy stub is unused. The original function runs its normal destructor and returns to the harness. The harness consumes the next fixed public test vector without reading the previous result or destination. [ARM64 fixture](finish.S)

QEMU runs this batch independently on `max` and `cortex-a53`. Its single-instruction execution filter records the thirteen archived watched PCs plus a delimiter at function entry. Every complete frame contributes six actual watched instructions, including the original decrypt entry and return, adapter retirement, and the exact caller acceptance or rejection branch. The two runs cover 512 native finish invocations. They do not use sockets or inspect guest registers, heap bytes, stack bytes or plaintext. [Native runner](finish.py)

The archived three two-client continuations on each CPU supply the complete common word, the slot-0 reselection, and the EOF outcome. A strict replay verifies the public monitor against its original graph and applies it to the common word plus each distinct native suffix. The accepted framed digest is present in the packet transcript and matches the SHA-256 commitment to the exact wire frame from the native paired run. On rejection the native caller's proved path makes no receipt call. The accepted octet, the archived one-bit change and EOF have paired byte-count observations. For all other completed octets the fixed incoming frame length and the absence of any outgoing receipt determine the totals. The projection assumes normal final-byte delivery and successful receipt writing in the accepting case. [Paired observations](../blocked-client-continuations/evidence.json) · [Packet transcript](../blocked-client-packet-replay/evidence.json) · [Queued authentication](../queued-authentication-verdict/evidence.json)

## Native and numerical connection

The checker reconstructs the public honest slot-0 session from its published test seeds, both Noise flights and its outgoing request. With the public T2, zero nonce and empty associated data, the reference ChaCha20-Poly1305 computation reproduces every fixed byte and selects the expected last tag byte. For this length, only the sixteenth tag octet varies. The checker reruns both native full-tag paths and both enclosing caller verdict paths with Z3 and Bitwuzla. It compares their address-and-instruction digests and every proof count with their frozen parents. Equality reaches the payload transformation and the application record checks. Inequality skips it. A well-formed accepted response hashes its original ciphertext and calls the framed digest writer. The parent arithmetic is a composition of linked symbolic cutpoints and eight archived HOL statements under its stated machine contracts. [Response opener](../model-decoder/client_response_open.md) · [Application caller](../model-decoder/client_application_verdict.md)

The common paired schedule is supplied from the existing measurements. This table establishes a fixed-test, fixed-prefix relation for one completed socket read or peer EOF. It assigns no deployment frequencies, private-key distribution, machine-wide leakage model or arbitrary scheduling guarantee.

## Replay and expansion

Use the repository-pinned Verus, clang, rust-lld and QEMU, plus the original proof Python environment with Triton, Capstone and cryptography. Set `TMPDIR` to scratch space for the linked guest. The checker builds its monitor in scratch and uses a short-lived executable file in `/tmp` for the compiled Verus monitor.

```sh
source scripts/env.sh
PYTHONDONTWRITEBYTECODE=1 python3.12 proof/native-last-response-byte/check.py \
  --client "$CLIENT_ELF" --qemu "$QEMU_AARCH64" --clang "$CLANG" \
  --lld "$RUST_LLD" --verus "$ZDR_VERUS"
```

The default replay checks the complete receipt byte for byte and rejects four changes to the finite classification or its observations. `rows.expand(receipt, cpu)` needs only the Python standard library and returns the 256 octets in increasing order followed by EOF. Its per-row fields include the public operand, watched suffix, marks, receipt bytes and commitment, and cumulative byte counts. [Checker](check.py)
