# Public input to the service-bound qualification guest

The host chooses the fixture before connecting to the measured guest. In
`recipient_pair_host.py::collect` the host records its challenge and selector
and sends the challenge followed by that selector. In
`recipient_origin.rs::guest` the guest reads both and passes the selector to
`qualify`. For both valid selectors the guest starts the same genuine client.
The signed two-arm role and image binding is in [recipient-client-role.md](recipient-client-role.md).

In the enrolled v2 origin (SHA-256
`89935e03c12bb3f9865f69bbe6b4badb8bc6beecdfb991fe0cc936e92795db62`),
`pipeline::acquire` constructs all 65 bytes from that public argument.

| Public selector | First byte | Remaining 64 bytes | Constructor instructions |
|---|---:|---|---:|
| 0 | 64 | ASCII `What is 2 + 2?` padded on the right with spaces | 48 |
| 1 | 65 | 64 ASCII lowercase x bytes | 44 |

Run `check_public_fixture_input.py PATH_TO_ENROLLED_ORIGIN` in the existing
Triton proof environment. The replay starts at function entry and follows each
selector to the initialized buffer. It rejects uninitialized stack reads,
requires every other memory input to be immutable ELF data, and checks every
result byte independently. It verifies that the initialized slot and width 65
are the arguments to the file writer at 0x1a3fd8 and that all paths reaching
that call pass the constructor. Preservation of the local buffer across the
intervening setup and its callees relies on the source's immutable local and
the implementations of those callees. The instruction totals stop immediately
after construction, before any of that setup.

## Consequence for the simulator

In the fixture interface the public selector uniquely determines the input,
even for an adaptive host. A simulator that receives the same public action
can compute the 65 bytes locally. It can reproduce the constructor's ordered
instruction path and its count before learning any current receipt or reading
the evaluator's private tape. The four-instruction difference across fixture
populations is therefore possible under identical real and simulated behavior
conditioned on each public action. Selecting populations by the public label
alone distinguishes those *populations* with advantage one.

In `instruction_count_game.rs` the simulator's plan receives a public action,
its memory, previously disclosed state and independent simulator randomness.
A fixture instantiation must put the selector in that action or in previously
established public state. To qualify arbitrary private inputs, the interface
needs a single public action compatible with multiple private records and a
custody path that keeps the record outside the host. To interpret the current
signed runs, the public fixture method above suffices for the input value.
Neither run samples an ideal implementation. Runtime coins, secret channel
keys, kernel grants, adaptive stopping, and their joint distribution still
need a deployment argument wherever they influence the simulator's observations.

The earlier host-side session launcher also has an explicit genuine/cover
process option. An observer admitted to read that argument can identify the
chosen process. A role comparison that assigns distinct visible argument
strings to the two worlds gives an immediate distinguisher. Applying that
test in the reduced retirement-count game would require its argument bytes
to appear in the game's observable projection. The signed paired guest
instead starts the same genuine process for each public fixture.
