# Per-connection byte order across an interrupted exchange

For either direction of a connection, every byte consumed by the receiving endpoint comes from exactly one earlier write to that connection, in send order. The proof covers a scheduler that can switch connections or directions at each committed byte, leave writes undelivered, and stop at any finite prefix. Connection identifiers and absolute offsets distinguish repeated byte values and byte-identical exchanges. [Verified executable FIFO and theorems](relay.rs)

## How to apply the result

`Relay::send(id, direction, source, budget)` records the actual initial bytes of a sender's slice. `Relay::receive(id, direction, destination, budget)` finds the next committed bytes at this connection's current read offset, writes them to the destination slice, and preserves its untouched tail. Each returned count is accompanied by the exact history extension. Allocation and ordinary return follow the Rust and Verus execution model. This reference implementation retains its event journal and scans it to find the next byte.

For a history produced by these operations, `read_origin(t,i)` proves that the read at index `i` has exactly one earlier write with the same connection, direction, absolute stream offset and byte value. `batch_projection` relates an endpoint operation to the exact selected stream and all unaffected streams.

`peer_prefixes(t,id,start,end)` proves that the read delta during the selected interval is a prefix of the write delta in each direction. Its inputs are a legal history, event indices satisfying `0 ≤ start ≤ end ≤ t.len()`, and equality of bytes already written and read on both directions of the selected connection at `start`. A fresh connection satisfies this last condition. A backlog at the start would let the receiver consume bytes written before the interval. The end can leave either direction partially delivered.

`delta(t,id,d,w,start,end)` selects a byte suffix by connection, direction, operation, and those indices. Direction `true` is client to service. Operation `true` selects writes. To apply the conclusions to the application, associate the four derived deltas with the four actual endpoint I/O ledger extensions on that socket lifetime. The proof obtains both prefix relationships from the FIFO execution. Matching two connections by their transcript contents would lose the occurrence identity the construction preserves.

## Production relay and host exercise

The pinned Linux parent accepts one TCP connection, opens one enclave VSOCK, clones those handles and calls `io::copy` once in each direction. The checker extracts the two copy calls, both shutdown paths and the worker join verbatim and compiles them against connected Unix-domain socket pairs. The host test runs four independent copies, including two with byte-identical request and response streams, one with the same prefixes and different suffixes, and an empty connection. A separate host test calls the verified executable FIFO with partial budgets and leaves two write bytes pending at interruption. [Production relay](../../tee/nitro/src/bin/relay.rs) · [Host fixtures](vectors.rs)

Multiple identifiers model independent connections. Applying this result to a deployment requires evidence that the endpoints share the specified socket association and lifetime, the OS and forwarded stream respect the committed FIFO bytes, and the four application ledger cuts correspond to the chosen interval. The host exercise covers the original forwarding block on Unix-domain sockets. Linux TCP/VSOCK semantics, connection admission, release identity and the trustworthiness of a deployed parent remain external assumptions.

## Replay

```sh
source scripts/env.sh
python3 -B proof/multiplexed-session-relay/check.py --check
```

The host fixture requires permission to create local Unix-domain socket pairs. It opens no remote connection. The standalone crate uses the application's exact `effects::prefix` definition. `stage.py::extend(lib)` registers the byte-identical relay module in a larger application proof. The checker uses one Verus worker with `--no-cheating`, executes the erased FIFO and original forwarding body, and rejects four mutations covering connection identity, direction, read offsets and the interval-start backlog.
