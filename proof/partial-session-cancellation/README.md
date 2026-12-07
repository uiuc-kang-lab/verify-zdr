# EOF during the first two handshake frames

When the responder is waiting for more of the client's first Noise flight, a terminal read stops that responder context. When the initiator is waiting for more of the second Noise flight, the same event stops that client attempt. In both cases a premature dispatch leaves the game ledger unchanged, an interrupted read remains retryable, and an accepted terminal read preserves every previous game call.

For every subsequent finite sequence of the original scheduler operations, the stopped address stays closed and no new ledger entry belongs to it. The address includes the side. A client attempt and responder context with identical numerical indices are distinct. Other clients and responders can still add genuine calls. The theorem preserves the complete earlier ledger, which can already include the initiator's published first flight or the responder's second flight. [Terminal state and suffix proof](isolation.rs)

## Where the result applies

The initial predicate reads the responder's actual first-flight buffer or the client's actual second-flight lane and cursor. A header or body may be pending. The EOF helper checks the stage and pending read size before invoking the original read operation. At a completed frame the helper refuses the late stop and leaves the frame ready for dispatch. The theorem also covers the original scheduled read and dispatch commands directly. The executable helper uses a Boolean to choose the ordinary retry or terminal transfer for the test. [Checked source contracts](lifetime_stage.py)

The original governed operation, `Quota::tick` and `Worker::execute` preserve the terminal-address invariant. When the quota actually services a pending EOF, the original worker closes the address without charging a game call. A quota or horizon stop can prevent the read itself from running. The finite-suffix theorem includes setup, new enrollments, reads, writes, flushes, responder dispatch and application operations. The backend and public point/digest implementations are generic. Logical game-call exclusion concerns calls that return through the checked scheduler. Kernel EOF delivery, thread cancellation, physical cleanup, the completion of blocked operations and the distribution of deployed schedules remain separate premises.

## Checks

The replay uses the frozen overlapping packet arbiter, checks the generated CryptoVerif game identifier and retains the executable bodies of the original staged modules. A single strict Verus crate checks the strengthened source contracts and finite-suffix induction. Negative controls conflate retry and EOF, discard previous calls, forbid foreign calls or credit an EOF that the quota refused.

The Rust vectors use the two archived public pairs of first and second flights and a recording fixture backend. For every wire offset from zero through 51 on each receiving side they attempt early dispatch, retry, stop and submit more operations. The sibling completes both its responder flight and initiator finish on the same machine. A separate check on each side consumes all 52 bytes and still dispatches the ready frame after the stop probe. The packet bytes are archived fixture inputs and the runtime records actual addressed backend calls at the original scheduler entry points. [Regression vectors](vectors.rs) · [Frozen packet arbiter](../overlapping-packet-arbiter/README.md)

```sh
source scripts/env.sh
python -B proof/partial-session-cancellation/check.py --check
```

The checker accepts `--sources PATH` for a sparse checkout and uses `TMPDIR` for the executable build. Without `--check` it prints the canonical receipt to stdout.
