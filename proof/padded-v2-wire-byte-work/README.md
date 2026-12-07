# Total byte updates in one enrolled V2 prompt parser

The original enrolled parser makes at most **100 byte updates per
enrollment**, across every input chunk in any finite prefix. This includes
the bytes it scans in a malformed final chunk. The bound holds even if
the reader returns single-byte fragments or polls an already completed
record. The number of calls, system-call time and time spent waiting have
their own costs. [Original parser](../padded-v2-prompt-wire-gate/wire.rs) ·
[Original wire gate](../padded-v2-prompt-wire-gate/wire_gate.rs)

The longest canonical record contains 50 bytes. The original decoder
rejects an individual chunk longer than 50 before it enters the byte
loop. Otherwise it calls its byte-update routine exactly once for each
byte in that chunk. The checker inserts an erased counter at that call
and verifies the original loop and early-return paths. Once the wire
gate stops, it returns before calling the decoder.

A running gate can have consumed at most 50 bytes while still matching a
canonical record or prefix. It may then receive and scan one further
chunk of up to 50 bytes before retiring. The proof assigns a live gate
100 units less the length of its current input, and a stopped gate zero.
For each feed, the verified number of loop iterations plus the successor
allowance is at most the predecessor allowance. EOF, explicit stop and
stock selections spend zero byte-update units. The original gate starts
with 100 units, so the bound applies to every prefix and every chunk
schedule on that gate. [Checked accounting](work.rs)

Applying this result to a deployment requires custody of one original
gate for the enrolled epoch. A deployment price still needs to cover
initial rendering, per-call dispatch, the work inside one byte update,
and reader I/O. [Fixed-profile assumptions](../padded-v2-fixed-profile/README.md)

## Replay

With the qualified Verus launcher and tools directory, use the
authenticated boundary and roster exports from the original wire proof.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-wire-byte-work/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

[Strict receipt](evidence.json)
