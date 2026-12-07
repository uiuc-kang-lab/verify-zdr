# What returned byte counts establish during an outstanding send

On one registered stream direction, let `S` be the cumulative bytes reported by completed sends, `R` the cumulative bytes reported by peer reads, and `B` the attempted count of the one outstanding send. Set `B = 0` between send calls. At every consistent observed cut, the set of possible kernel acceptance counts in the ordered count model is exactly

```text
max(S, R) ≤ accepted ≤ S + B.
```

The lower endpoint gives a causal witness at every prefix. A newly returned peer read may raise it before the sender returns. A later sender return must cover the bytes already observed by the peer and must fit its original requested count. For example, after a send requests seven bytes and its peer reads three, the feasible counts are three through seven. A subsequent sender return of two is inconsistent. A return of five settles the count at five and leaves three bytes consumed by the peer. Waiting or stopping requires no future return. [Exact interval, converse and example](frontier.rs)

The source bridge invokes the original enrolled relay adapter. For a matched peer read, it identifies the returned bytes with the addressed ciphertext slice and updates the count history. For a matched sender return it preserves the relay journal and peer cursor and reconciles the actual native count once. Both calls preserve the shared handshake resource. The source relation assumes the observed count history starts at the same offsets and tracks the same outstanding send. A legal count by itself supplies neither ciphertext contents nor socket provenance. [Source bridge](source.rs) · [Overlapping physical publication](../padded-overlapping-publication/README.md)

At a cut shared by several enrolled stream directions, the possible vectors of accepted counts are exactly the product of their individual intervals. An observation on one direction allows every other outstanding send to advance silently within its own attempted count. It leaves those peers’ returned-read counts unchanged. The proof constructs a single kernel history for each feasible vector and handles any finite interleaving and stop. A checked example rejects a peer read on a second socket when all seven attempted bytes belong to the first socket. This result describes count feasibility. The transport’s joint distribution over those counts remains a separate input. [Joint cut theorem](interleaved.rs)

The checker merges request and response observations for both workers into one four-direction history per loopback case. It orders send entries by their recorded start times and send and receive returns by start plus measured duration. At equal timestamps it orders sender events before peer returns, then orders by direction and original call order. It strictly verifies each directional final count and one jointly reachable final vector per case, including all six partial responses. These are feasibility checks against recorded syscall intervals. Assigning an exact time to an internal kernel acceptance requires additional instrumentation. [Timed transfer evidence](../padded-transfer-observations/README.md)

Use the pinned native Rust and Verus environment with Python 3.11 or later. Run from the checkout root.

```sh
python3 -B proof/padded-transfer-frontier/check.py > /tmp/padded-transfer-frontier.json
```

The checker rebuilds the boundary and roster, compiles the original publication path, count proof, source bridge and measured cases together, and rejects three semantic mutations. They allow a sender to retract observed bytes, treat the entire requested count as already accepted, or apply an observation to the wrong socket. [Checker](check.py) · [Verification receipt](evidence.json)
