# Local TCP transfer observations

The six VM2 interruption cases ran on Linux loopback under `strace`. Each case used two distinct authenticated connections. Both services successfully sent their full 61,474-byte response. The interrupted client read exactly 3, 4, or 61,473 bytes and called `shutdown(SHUT_RDWR)`. The survivor read the full response, returned its own 36-byte framed receipt, and its service read that receipt. The original fixture independently checked the six private deliveries and six service confirmations. [Syscall metadata](evidence.json) · [VM2 fixture and cutoffs](../padded-vm2-interruptions/README.md)

The auditor groups both directions of each TCP pair by its loopback ports, then identifies the client and worker by the unique framed challenge. It reconstructs the challenge, offer, two handshake flights, protected request, protected response and receipt from successful syscall bytes. It compares the service's complete response, the client's actual response prefix and both sides of the receipt to the fixture's capture. It also checks that the request and handshake bytes received equal those sent. Two negative controls alter the observer's received prefix and the final byte of the service's response on the interrupted connection. The latter byte was sent but never read by that client. [Stream reconstruction and controls](audit.py)

Each public call record identifies the socket role, syscall, requested count (`attempted`), return value, and the number of successfully transferred bytes in each protocol phase. Shutdown has a null requested count and a zero return value. `start_us` is the strace entry timestamp in microseconds since the Unix epoch, and `duration_us` is the reported syscall duration in microseconds. Grouping by case and worker lets a reader compare intervals across the two sockets. A successful send describes local kernel acceptance. The separately measured receive establishes which bytes reached the peer application.

These measurements describe one instrumented run with explicit controller gates. Scheduling, loopback, tracing overhead, and the fixture's deliberate cutoff affect the observed calls and times. Estimating a production timing or short-read distribution would require a sampling design and deployment observations.

## Reproduce

Use Linux, `strace` with decoded TCP endpoints, and the original VM2 fixture prerequisites (Rust 1.100.0, bootstrapped Verus sources, offline locked Cargo dependencies, and Python with `cryptography`). The checker builds the original staged example, traces only its execution, audits the raw transfer bytes in a temporary directory, and emits public metadata. The saved run records the example and tracer hashes. Layout of syscall fragments and timestamps can change in another run.

```sh
python3 -B proof/padded-transfer-observations/check.py > /tmp/transfer-observations.json
python3 -B proof/padded-transfer-observations/audit.py --evidence /tmp/transfer-observations.json
```

Use `--fixture-checkout PATH` for a separate bootstrapped checkout with the same pinned fixture sources. Use `--binary PATH` to trace a prebuilt example and record its hash and supplied-binary provenance. The default saved-metadata audit checks the interruption matrix, phase and byte totals, timestamp fields and source pins. Raw byte comparisons require generating a fresh run, or supplying an independently retained directory with its VM2 `capture.json` and strace `thread.*` files.

```sh
python3 -B proof/padded-transfer-observations/audit.py
python3 -B proof/padded-transfer-observations/audit.py --raw /path/to/raw-run
```
