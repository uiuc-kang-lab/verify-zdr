# Overlapping public requests on one packet scheduler

Two owners can release requests before either receives a reply. This arbiter retains the requests, selects an already released handle, invokes the original governed packet scheduler once, and keeps its actual result until delivery. The board accepts a new release from an owner after that owner’s previous reply has been delivered. Different owners can be serviced and delivered in either order. The board supports a finite number of owners within ordinary Rust storage and allocation limits. [Board and worker](arbiter.rs) · [Composition](composing.rs)

Each handle retains its exact `Scheduled` input. The input itself supplies the role and lane. Setup uses one control owner. The closed `Arbiter` owns one `Quota` for its lifetime. A worker step records the actual result, addressed input, prior and final charged-call ledgers, and the permitted game port. Each step also retains the original scheduler’s completed backend rows immediately before and after the call. `backend_segment` proves its exact internal transcript extension is empty or consists of the addressed issue followed by that invocation’s genuine returned class, including a silent return. Successive worker steps share the intervening machine state and the same internal return history. The public reply for a handle comes from the retained worker result for that input. A request can remain waiting, a selected operation can remain blocked, and a completed result can remain buffered when the observation ends.

`two` runs two released handles through that same worker in either selected order, then delivers the left reply followed by the right. Its theorem identifies each returned value with the actual worker step for the corresponding handle. The results can depend on the selected service order. A checked test backend remembers whether it has seen an earlier responder invocation. With two distinct context addresses, the first response tag for owner A changes from 0 to 1 when the other invocation runs first. [Two-request theorem and stateful counterexample](composing.rs)

## Observable events and causality

A release delegates one concrete input to the board. Selection passes it to the worker. Storing the actual result permits a later reply. Delivering a handle twice fails, as does selecting another handle while a chosen job is outstanding. The source signature distinguishes an unavailable board delivery, a delivered scheduler quota stop, and an admitted scheduler operation whose backend returns silently. A local operation such as a partial read can complete without invoking any traffic port.

`Causal::turn` uses one fixed seed and the earlier queue-management marks to choose service, delivery or waiting. The marks contain release handles and owners, selections, completed handoffs back to the board, and delivered handles. They contain no packet body, backend reply value, future release or opposite-arm state. Equal marks and seed yield the same decision for the same rule. An input release still needs a causal source of its own. The two-handle fixture rule uses seed parity for the service order and delivers handle 1 followed by handle 0. [Public policy](policy.rs)

The board also retains the order of input releases and external replies. Its proof-only sequence binds the full operation and result to their occurrence. A particular observer can apply a common authorized projection to that sequence. The prefix theorem keeps the same observed prefix when a later suffix is added. A reduction using the internal management marks needs access to those marks. An observer of only relay reads and writes needs its own projection.

## The limit for genuinely overlapping backend entries

The prior scheduler enters its backend through an exclusive Rust borrow. For its exact issue/return history, every two entries have a return between them that belongs to the first entry. Consequently a native observation that establishes **A entered, B entered, A still awaiting its backend return** cannot be reproduced on the same complete observable alphabet by one such worker, even for otherwise independent mathematical operations. Hiding an internal return changes what can be concluded from the observation. [Checked obstruction on the original transcript](separation.rs) · [Original entered-call proof](../pending-packet-activations/README.md)

A native application of the positive result needs a sound binding from each released operation to its owner and bytes, a compatible linearization on one actual packet-game state, genuine per-owner returned values in that order, and agreement on the observable release and delivery cuts. A claim that multiple linearizations yield identical observations needs a commutation or observational equivalence argument for the relevant backend state. Per-connection byte ordering establishes a separate prerequisite. [Resident ownership](../noise-packets/resident_admission.md) · [Interleaved byte relay](../multiplexed-session-relay/README.md)

## Archived and executable checks

The immutable `max/honest` and `cortex-a53/honest` relay captures have identical public packets and order. Using zero-based token indices, the final returned first-flight write targets the framed service at 19 and the original service at 37. The relay reads complete second flights from the original service at 38 and the framed service at 39. The checker feeds the 36 archived first-flight write groups through the ordinary scheduler readers, splitting a group at an actual frame read boundary when needed. It releases each responder operation at that service’s final group. A deterministic replay backend checks the exact first flight and returns that service’s recorded second flight. Both service orders reproduce the two archived public replies byte for byte in the observed order. The capture leaves the hidden native backend call order unresolved. [Archive reader](archive.py) · [Original native schedules](../model-decoder/interleaved_peers.md)

A separate threaded run holds one genuine responder method at entry while the board releases a third owner and delivers a previous owner’s buffered result. At that cutoff one backend invocation is pending and another public request is queued. The split interface requires the job to reach its designated worker, and the returned capability to reach the board with the same selected address, exact input and worker-history prefix. The closed single-owner API performs those joins directly. Neither the fixtures nor the theorems determine a deployment population or probability.

```sh
source scripts/env.sh
python3 -B proof/overlapping-packet-arbiter/replay.py > /tmp/arbiter.json
cmp /tmp/arbiter.json proof/overlapping-packet-arbiter/evidence.json
```

For a sparse worktree, provide `--source-root` pointing to its full pinned predecessor checkout. All strict verifier runs, including semantic negative controls, use one worker.
