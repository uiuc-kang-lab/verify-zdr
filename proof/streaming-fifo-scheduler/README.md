# An executable FIFO rule for the overlapping packet arbiter

The #402 arbiter exposes a verified scheduling interface and a two-handle example. Here a single program serves any representable number of releases, in release order, on the arbiter’s original shared quota. The service and delivery queues may both be nonempty. The seed is a fixed public input. Its parity selects a window of one or two slots. The same program works at every horizon and claims no particular distribution on schedules.

## Decisions from an observed prefix

A cursor retains counts of successful releases, completed stores and delivered replies, and one bit recording a selected worker. Handles are numbered at successful release. The controller does the following at each management decision.

1. If the worker is free, a request is waiting, and the window has room, select the oldest waiting handle.
2. Otherwise deliver the oldest completed, undelivered handle if there is one.
3. Otherwise wait. When a live worker has no earlier buffered reply, a finite prefix can stop here without an invented answer.

Only an actual return for the active handle increments the store count. The checked buffer limit includes the in-flight handle. Release refusal appends no mark. The real board still enforces one outstanding request per owner, including while a reply is buffered. Arbitrary releases by admitted owners can interleave with pending work. A quota stop is an actual delivered value distinct from an absent reply or an unfinished worker.

`Heads::accept` and `fifo_fold` specify the accepted management language. The executable `Cursor::observe` consumes one prior `Mark`. Wrong handles, an early or duplicate store, out-of-policy choices and an unrepresentable release move it to an absorbing rejection. `admitted` distinguishes a rejected prefix from a legal wait. A fold alone checks the handle protocol. The original board separately checks owner admission, call legality and genuine answers. Its occupied slots are classified against the cursor for every reachable live-controller state.

## Checked application entry points

- `Fifo` implements the existing `Selector`. `fifo_turn` calls the original `Causal::turn` and exposes its actual worker and reply postconditions. That entry point replays the complete management history.
- `FifoBoard` owns the original `Board` and a persistent cursor. Every admitted original release, selection, store and delivery appends the corresponding mark to its real board. Every `advance` returns the same choice that `Fifo` would compute on that exact full trace. Induction from the empty board establishes the cache equality internally. This streaming path never scans the mark history to make a decision. It cannot choose an unavailable row. The split API moves the real `Job` to the worker. The caller routes its actual `Ready` back to the matching board and keeps using the same worker. While it is pending the board can accept more releases and deliver earlier replies. An external cutoff takes the achieved prefix.
- `Streaming::new/release/turn` retain the original `Worker` and quota internally. Service executes the genuine operation for its selected handle exactly once and buffers its return. A delivery adds exactly that reply to the source application's public surface. Service alone preserves the surface. At a boundary with no in-flight worker, `2 * released - stored - delivered` is the exact number of further non-waiting turns after releases cease, provided each worker invocation returns and the controller keeps taking turns. Each service or delivery decreases it by one and a wait is equivalent to zero. In the split interface the number of remaining selection/store/delivery marks is `3 * released - 2 * stored - delivered - working`, where a true bit contributes one. This arithmetic supplies no wall-clock bound on an unreturned call.

The stage verifies the frozen arbiter sources and all their original obligations in one crate. It adds a checked postcondition, a specification accessor and one extensionality assertion to expose preservation of older board rows on a successful release. The original executable board and worker code is preserved.

## Resource and observation assumptions

Each appended mark and each streaming scheduling choice uses a constant number of machine-word operations and a constant number of words beyond the original arbiter. Release is a single update after the source board accepts it. Incremental scheduling across T marks and K turns costs O(T+K) extra word operations. The compatibility selector replays T marks in O(T) time per call, constant extra space, and O(KT) across K turns bounded by that prefix length. The verified Rust uses usize-sized handles and counters, a u64 seed, representable vector lengths, and the source allocation semantics. In a bit-cost model the indices need O(log(T+2)) bits and additions/comparisons operate on those indices. The controller is uniform in the sense of one algorithm for all input lengths in this domain.

The original arbiter retains all management marks and per-release slots and payloads; it scans earlier rows for owner conflicts at release. Its ordinary RAM allocation, byte processing and oracle costs (including a potentially blocked call), the number of releases or empty polling turns, and the resource and trace legality of any underlying challenger must be budgeted separately. A polynomial deployment simulator also needs polynomial bounds on these inputs, calls and operations. Neither resuming a timed-out oracle with a guessed return nor observing protected state is part of the program.

The management interface supplies the accepted release and a handle, the controller's own selection and delivery, and notification that its selected call actually returned. The rule ignores owners, operations, packet bytes, answer contents and protected state when making choices. The existence and timing of a return may affect the order of external releases or decisions. Applying this rule to an actual packet game requires an admissible interface for those events, a public driver for releases, turns and cutoff with the right joint law, and a fixed public seed or a legal sampler if randomized. An outside observer who sees only the socket transcript cannot necessarily reconstruct this management trace. Equality of scheduler choices on the same management prefix alone establishes neither equality of backend outputs across unrelated runs nor the deployed observation law.

## Executable examples and coverage

Both original full-replay and streaming controllers run on independently initialized copies of the same benign two-lane oracle fixture. Three owners release requests before the first turn. The successful responder bytes reproduce the archived per-lane bytes for two historical profiles. The third request receives an ordinary setup refusal. Both window sizes drain in six non-waiting turns. A separate worker-thread fixture holds an actual responder, accepts a third release, delivers the earlier reply and observes a legal wait before resuming the worker. Additional fixtures exercise a genuine quota stop and rejection of a non-FIFO management prefix.

The archive itself is a counterexample to exact FIFO delivery coverage. It released responder lanes 1 then 0 and observed replies 0 then 1. These FIFO runs deliver replies 1 then 0. The checker reads the historical events and checks both sequences. The two identical historical profiles do not give a deployment coverage frequency or a numerical error bound. The bound for uncovered schedules and the feasible joint deployment law remain separate application premises.

From a full checkout with the pinned toolchain, run the following commands.

```bash
source scripts/env.sh
PYTHONDONTWRITEBYTECODE=1 python3 proof/streaming-fifo-scheduler/replay.py
```

Use `--source-root` to select the checkout containing the frozen dependencies and `--work` for a scratch directory. The receipt records the strict whole-crate count, semantic mutation results, fixture outputs, input digests and the toolchain. The positive and mutant runs each verify the whole crate with the same strict flags. Every mutant must generate a semantic proof failure in the particular method whose implementation changed.
