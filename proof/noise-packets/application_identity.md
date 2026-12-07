# Public bootstrap IDs and application call addresses

A responder epoch and an initiator attempt use separate zero-based ID spaces. The driver's executable epoch and attempt books determine the public enrollment view. Its attempt sequence records the epoch argument of each successful `Attempt(ctx)` in insertion order. [Proof contracts](application_identity.patch)

| Public operation | Verified result |
| --- | --- |
| `Epoch` with capacity available | Returns the previous epoch count and creates a fresh server seat at that ID. |
| `Attempt(ctx)` when `ctx` exists and attempt capacity remains | Returns the previous attempt count, appends exactly `ctx` to the attempt sequence, and creates a fresh client seat at the returned ID. |
| Enrollment outside these bounds | Returns `Refused` and preserves the entire enrollment view. |
| Other setup commands | Preserve all seat addresses. Every previously occupied seat retains its position across setup. |
| First-flight or application event | Preserves the entire enrollment view, including attempts that remain unfinished. |

On each call appended by an application step, the caller supplies a side and a seat ID. For a client seat `i`, the appended call has session `i` and context equal to the original `Attempt(ctx)` at index `i`. For a server seat `j`, the appended call has context `j` and session zero. The scheduler invariant also makes the result available for every entry of the complete accumulated application history after later registrations and transfers. The result covers initiator finish, send and receive, and responder receive and send. Within the public scheduler the same initiator relation also holds for a successful or silent first-flight publication. The address identifies the local game invocation. Peer authentication, byte delivery and the relationship between distinct endpoint instances require separate premises.

The checker stages the existing scheduler articles from their verified receipt. It then adds the enrollment postconditions and proves them through the same executable driver, history, stream, pool, sessions, lane and scheduler methods. It compares the compiler's full printed MIR for the original and strengthened crates after removing source coordinates from Rust's generated impl and closure names. It replays the strengthened crate with strict Verus and runs an erased Rust client against the normal scheduler API. [Checker](check_application_identity.py) · [Previous scheduler evidence](application_scheduler_evidence.json)

The runtime cases enumerate four setup operations across zero and nonzero capacities. An additional schedule enrolls new epochs and attempts during a partial second-flight write, lets two attempts share an epoch, and inspects the actual addressed backend calls. The existing swapped-seat and receipt schedules also run. The negative controls replay altered executable sources against both sets of contracts. [Schedules](application_identity_vectors.rs) · [Evidence](application_identity_evidence.json)

To replay from the repository root, run

```sh
source scripts/env.sh
python3 proof/noise-packets/check_application_identity.py
```
