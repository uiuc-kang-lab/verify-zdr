# B’s request decides whether A may resume its response write

The local TCP experiment parks A in its response writer with a complete 16,425-byte observed request. B runs in a separate pool. Each pool selects an enrolled connection by socket, context and attempt. The numeric address may coincide across pools. The local experiment uses a separate socket pair and labels for each worker. [TCP gate](../padded-interleaved-starts/peer.rs) · [Recorded runs](../padded-interleaved-starts/native-evidence.json)

The checker inserts a ghost snapshot immediately after the existing request transfer in B’s actual pool driver. Every subsequent return carries that snapshot. This fixes the end of B’s request observation even when a later receipt adds bytes to its service socket. On a selected route, the snapshot carries the original address, exact public request and the spent flag. The theorem applies to the fixture’s request width, its two read counts and a stream that delivers a prefix of B’s own frame. The abstract I/O interface alone permits unrelated bytes from the peer. [Checked observation](gate.rs) · [Source and mutation checker](check.py)

| Request bytes delivered to B | Client I/O at transfer | Service read call | Decision for A |
| --- | --- | --- | --- |
| 11 | Full 16,425-byte write and successful flush | Requested 16,425, received the first 11, returned false | Deny. B stops before publication and returns no private record. |
| 16,425 | Full 16,425-byte write and successful flush | Requested 16,425, received the exact request, returned true | Permit A to attempt its response write. B completed request transfer. |

The permit is the equality between B’s observed count and the length already reported by A. B can reach a later failure without revoking that permit. A must already have reached its gated response writer and receive the decision on its own channel. Completing A then requires successful response write and flush, a full matching client read, and a successful receipt and private poll. Independent service confirmation consumes the corresponding receipt. The two fixture runs witness these subsequent outcomes for their specific sockets. The formal result concerns the checked request I/O boundary and the public count decision. OS delivery, thread scheduling and timing remain external. [Original completion](../padded-socket-completion/completion.rs) · [Stream adapter](../padded-socket-request-stop/peer.rs)

Run `python3 -B proof/padded-peer-request-gate/check.py EXPORTS` with the qualified Verus environment. The negative controls invert the gate, substitute the delivered count for the requested width, and disclose the unread suffix of B’s request. [Verification receipt](evidence.json)
