# Partial public observation of an honest offer

`capture` runs the original bounded offer encoder on a public setup key, deployment and a positive returned document of 1 through 12,262 bytes. It invokes the original framed sender, forwards an ordered prefix of the bytes that sender actually emitted, and passes that prefix to the original framed reader. It returns the sent byte string, relay reach, client consumption, and the two separate I/O results. A read failure can leave bytes in the client buffer. Only bytes inside the recorded consumed prefix participate in the observation.

For selected request/response limits 16,392 and 61,440, the original frame is unique for the given key, deployment and document. It begins with the four-byte big-endian length of the body, followed by the 176-byte offer header and the original document. For each of the three observers, let `k` be its actual observed byte count. Before count 181 its observed document contribution is empty. After that point it has exactly the first `k - 180` bytes of the originally returned document. A successful frame read implies the complete original body was consumed. A partial observation determines neither the unobserved tail nor a completed attempt, approval or subsequent protocol decision.

## Arbitrary finite cuts

The formal model records three byte strings. Each positive sender operation appends from the next native frame slice. Each forwarding operation can copy only bytes already sent. The client can consume only bytes that have reached it. The two native endpoints finish their four-byte prefix operation before either starts its body operation. Forwarding may coalesce or divide sender operations. No coupled partition or delivery fairness is assumed.

| Theorem | Guarantee |
| --- | --- |
| `unique_body`, `sender` | The original encoder selects one canonical body, and the original writer's emitted bytes are a prefix of that body's frame. |
| `induction`, `visible` | Every accepted finite interleaving preserves all three byte prefixes and the exact document contribution of any selected lane. |
| `earlier`, `cancel_now` | Every reached operation boundary has a well-defined prefix, including the initially empty prefix. Global cancellation preserves its observed bytes and rules out future steps. Each endpoint can also stop independently. |
| `shorten`, `phase` | Any smaller positive count up to an admitted send, forward or receive count is a legal short-transfer schedule, with the corresponding shorter public prefix. A zero-length cut is the prior boundary. |
| `interrupted`, `cannot_continue` | An interrupted operation leaves the cursor and all public bytes unchanged. A zero or hard error closes its lane. A global stop disables all later operations. |
| `client`, `capture` | The actual byte-preserving reader identifies complete bodies only on success. The executable replay couples sender and reader through the actual public relay bytes and supports independent positive counts, interruption, failure, zero and cancellation. |

A cut inside the byte range of a single historical positive syscall either describes an abstract projection of the ordered bytes or a feasible different short-return schedule. Establishing an additional externally observable cancellation point *inside the already completed native syscall* would require another observation model. `capture` uses positive count scripts and a fixed maximum relay reach as a deterministic source-level instance. An unavailable request count terminates that script. The mathematical interleaving theorem expresses valid interleaved schedules. These arguments assume identified endpoints, preservation of byte order and byte values between them, and the stated returned public document. Reordering, replacement, replay from another connection, external timing and authorization need their own conditions.

## Historical public replay

The checker pins and reconstructs each selected native profile's complete historical offer-wire report. The original and framed service profiles share the selected client and byte-level trace. The archived native sender counts were 1, 3, 17, 257 and 4,298. The independent receiver counts were 2, 2, 5, 128, 186 and 4,253. The 4,396-byte AWS sample and complete 4,576-byte frame reproduce the archived digests. The historical fixture had a synthetic issuer response and its client later rejected the document. This checker reuses the archived native reports and runs ordinary source software on those recorded public inputs.

The executable fixture checks every cut from zero through 4,576 independently on the sender, relay and client. It also checks schedules with distinct sent, reached and consumed counts, and an exact replay of the two archived positive partitions. The complete replay uses `python3 proof/offer-wire/check_offer_prefix_observation.py --verus "$ZDR_VERUS"`. The receipt records source and tool hashes, native profile identifiers, cut examples and semantic mutations.
