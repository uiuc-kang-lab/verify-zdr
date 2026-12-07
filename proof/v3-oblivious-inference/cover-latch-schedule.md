# Public notification scheduling across the two client roles

Both successful service-bound qualification fixtures launch the genuine role of client f9550dd6. The measured origin sets that role before spawning the client for both public selectors. The admitted selector exercises a genuine byte of one and the refused selector a genuine byte of zero. The same client ELF contains a cover branch with a distinct coordinator. Historical cover captures belong to their own enrollments. [Measured role check](recipient-client-role.md) · [Signed v2 fixtures](recipient-pair-v2-fixture) · [Existing cover captures](isolated-application.md)

The cover and genuine coordinators both start the public dispatcher at 0xa7ef80. The cover first writes its one-byte eligibility cap to an owner descriptor, waits for a one-byte owner reply, and rejects every unsigned reply above its cap. A valid reply can be zero even with cap one. On a successful clock call the two coordinators apply the same publication rule: the monotonic sample must precede the release deadline and an atomic compare-and-swap must find the empty byte (2). A dispatcher which already closed the latch (3) prevents late publication even if the earlier clock sample was timely. [Enrolled machine replay](cover_latch_schedule.py) · [Consumer and queue cuts](notification-release.md)

| Conditional publication interval | Instructions through success | Owner write / read instructions |
|---|---:|---|
| Cover, connection established and frozen record absent | 354 | 79 / 202 |
| Cover, connection established and frozen record present | 355 | 80 / 203 |
| Genuine, cutoff result available and ready byte about to load | 84 | No owner operation |

The cover's record-present path adds exactly one instruction, the load at 0xa7845f. With a record present, the ordered PC and address traces are identical for cap zero/owner zero, cap one/owner zero, and cap one/owner one. The genuine path also agrees on both bit values. The two role intervals begin at different program states. Combining their subtotals requires the earlier role-specific prefix and a common physical cut.

Run `cover_latch_schedule.py CLIENT KERNEL` in the pinned Triton environment. It executes the Rust read/write routines, multithreaded glibc cancellation wrappers and the enrolled fast vDSO clock. The owner grants each transfer in one positive byte; a pending read can stop immediately after its syscall instruction. The checker tests all 256 owner replies for each cap, all four reachable slot byte classes, and clock samples immediately before, at, and after the deadline. It rejects changes to owner-cap equality, strict deadline equality, and the expected empty slot.

For the notification-only projection a shared dispatcher opportunity suffices once both coordinators publish the same authorized byte before the same atomic probe. Credentialed receipt further requires the kernel packet copy and receiver cuts. A full deployment comparison also needs an explanation of how the cover owner's blocking return, role-specific work, and all other observed scheduling history are generated from public history and authorized leakage. These conditions are distinct from varying the public fixture in a genuine-only launch. [Dispatcher comparison](public_dispatcher.rs) · [Observer refinement](notification-receipt.md)
