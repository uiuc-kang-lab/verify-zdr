# Outstanding addressed reads

An enrolled worker has one read ticket slot. Submission stores the physical backend’s ticket, its per-worker identity and the full command. Polling with the same address, phase, offset and budget can report a public `Wait` while that ticket remains outstanding. All submitted polls together still account for one read invocation. A crossed poll or second submission is denied. Another worker can submit and finish a read while the first waits. A host can halt with tickets still outstanding. The terminal cut retains the tickets and denies subsequent attempts to operate on them. [Verified controller](pending.rs)

The extended public trace distinguishes waits, returned reads, denied operations, transport faults and halts. A wait leaves the entire original public memory intact, including the cursor, both observed byte prefixes and receipt state. A true returned `Absent` advances the addressed phase. `poll_eager` feeds each admissible completion through the original port generator and eager world and proves that the public event, next memory, protected queue and private delivery agree. A transport fault ends that lane and records a distinct diagnostic. The completion projection theorem covers arbitrary finite traces of these read-control events. [Original generator](../padded-simulator-port/port.rs) · [Eager world](../padded-eager-simulator/eager.rs)

The raw platform boundary is explicit. The backend must submit once, poll the same handle, preserve its identity across waits and supply correctly tagged completions. Each call is charged to one worker. The controller accepts a begin command which the original generator can issue from its current public cursor. A returned framed fragment has the original budget/end-marker convention. Mapping TCP reads to those framed replies requires a justified frame boundary. A premature short read can carry bytes without certifying the end of the frame. The native fixture treats that case as a fault and stops the lane. A platform's explicit refusal is a separate outcome from socket EOF.

The loopback replay links against the erased verified controller. Each submission starts a blocking `TcpStream::read` in one thread. Polls inspect the retained thread handle. The fixture runs both worker orientations, checks repeated pending polls and crossed commands, completes the other worker first, and releases the original call. It also checks a positive-budget end probe that waits for actual EOF and halts with a different probe still outstanding. It closes and joins the retained call after the terminal observation. The native backend and the physical scheduling premise remain outside the universal Verus proof. [TCP replay](native.rs)

An extended host may use the address, placement and count of waits in its next decision or final test. The formal example distinguishes a one-wait history from an empty history even though their completed reads and final memory are identical. Applying a synchronous application bound requires a coupling that reproduces those extended observations on both sides or a separate bound on their disagreement. No fairness, eventual return, or wall-clock duration follows from this model.

Run the checker with the native environment used by the [registry read check](../padded-registry-reads/README.md).

```sh
python3 -B proof/padded-outstanding-read/check.py
```
