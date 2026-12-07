# Two-worker TCP response interruptions

This fixture uses two independently enrolled loopback TCP connections, the local test issuer and distinct synthetic requests and results. In each run, both workers reach a pending response read. The controller interrupts one client and allows the other to finish on its existing connection. Each service writes a 61,474-byte response frame. The chosen cutoff counts bytes received by the interrupted client, including the four-byte length header.

| Interrupted client | Bytes received before cancellation | Successful recipient |
| --- | --- | --- |
| A | 3, 4, 61,473 in separate runs | B |
| B | 3, 4, 61,473 in separate runs | A |

The fixture allows both services to finish their writes. At the selected client's pending read, the controller allows it to read exactly the cutoff from its socket, then the adapter shuts down both directions and returns a short-read failure. The survivor stays at its own read gate until that failure returns. The event log records the controller's observations at these gates.

The survivor's client writes a 36-byte receipt. Its first four bytes encode the digest length. The remaining 32 bytes are SHA-256 of that worker's response ciphertext body. Service confirmation is a separate scheduled action after private delivery. The cutoffs exercise an incomplete header, a complete header with an empty received body, and a frame missing its final byte.

## Reproduce

Run from the repository root. The live command needs Rust 1.100.0, the pinned Verus source under `.tools/verus-source`, the Cargo dependencies in `tee/Cargo.lock` available offline and a Python installation with `cryptography` available to `python3`. It writes a fresh capture to the specified path. Fresh challenges and session keys change the ciphertext on every run. [Toolchain setup](../../scripts/bootstrap.sh)

```sh
python3 -B proof/padded-vm2-interruptions/replay.py > /tmp/vm2-evidence.json
```

The audit command uses the Python standard library and the checkout. By default it reads the saved evidence. Pass the fresh capture path as its argument to audit that run instead.

```sh
python3 -B proof/padded-vm2-interruptions/audit.py
```

The saved run used AArch64 Linux, Rust 1.100.0, Python 3.9.25 and cryptography 36.0.1. It tested the shared sources at `0e6cbc1c71fcb9c5df90a265e2eadf0ce09897b9`. The capture includes SHA-256 hashes for 152 inputs, including the VM2 fixture and audit. All six interrupted clients produced zero receipt bytes and zero private records. All six surviving clients delivered their own record exactly once, and all six surviving services confirmed their own receipts. In-memory controls corrupt one received prefix and assign the successful receipt to the interrupted client. The auditor rejected both changes. [Captured events, byte streams and input hashes](evidence.json)

These six controlled runs exercise local protocol behavior. Estimating deployment interruption rates requires observations from a deployed system.

[VM2 assignment](../../assurance/parallel-v2/VM2.md) · [Two-worker TCP schedule](../padded-joint-schedule/REPLAY.md) · [Socket completion](../padded-socket-completion/README.md)
