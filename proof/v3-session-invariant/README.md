# V3 synchronization across application seats

The executable adapters maintain one invariant between the comparison application's `Sessions` and the V3 experiment. For every context, attempt and socket, the application holds exactly the protected record in the game's parked map, including its bytes. The simulator's saved count equals the length of that record. An address in the game's used set cannot be due again for its current application order. These facts cover distinct addresses that name the same socket as well as operations on different sockets.

The initial state can come directly from the actual session constructor, or from a valid populated application in which no V3 record has yet been disclosed. Every accepted prepare establishes freshness internally and privately saves the addressed count. Every submission with a matching notice uses the application's actual outcome. A published response adds its original produced bytes to the protected receipt queue. Suppression consumes the pending notice without adding a receipt. A missing notice or a proposed count that differs from the saved count leaves both states intact. A malformed proposal stutters at the adapter boundary. The original game proposer always supplies the saved count when it issues a submit directive.

The executable prefix loop permits every finite sequence of these actions and every stopping point. The individual adapters also permit choosing the next action after observing the preceding result. An additional framing lemma covers application progress that preserves the seat array and application validity. Extending the invariant through other seat-changing scheduler operations, completing queued receipts and equating deployment observations with the game remain separate obligations. The host-preparation projection is the one with optional notice sharing disabled.

Replay with the continuity graph's lower exports and the qualified V3 comparison application exports in the pinned verifier environment.

```sh
python3 -B proof/v3-session-invariant/check.py /graph/applications/exports /v3-exports
```

The checker compiles the original joint game, its V3 transition witnesses and the synchronization code together. Two negative controls alter the submitted count and the prepared context, respectively.
