# Frame ownership across interrupted worker epochs

A worker’s successful all-page check covers one epoch at one stop. It can still propose a handoff while another live worker claims a physical frame in its registered stack inventory. The shared custody book checks those other claims before transferring any frame. One remaining claim keeps the entire proposed handoff pending, even when the other worker has yet to cancel. [Global state machine](book.rs) · [Evidence](evidence.json)

| Operation | Effect on the book |
| --- | --- |
| Observe | Append one native milestone and its optional architectural event to the common chronological tape. |
| Enroll | Register a new epoch ID, principal, stack pointer and the PFN backing each intersected virtual page. Each PFN must still belong to that principal at its current recorded allocation generation. Repeated virtual aliases are permitted. The new record captures those generation identities. |
| Transfer | Read the original owner and stack pointer from the registered epoch. Require the earlier all-page and stage-1 authorization at the current cut, verify each PFN against its admission, and check every active foreign epoch. If all checks pass, consume the epoch and install the destination principal and the matched allocation position on every distinct PFN together. |
| Reject | Preserve the complete prior state. A retired identifier cannot be enrolled again. Disjoint active worker records retain their original claims. |

**Allocation identity survives a recycled lease number.** The generation is the allocation event’s index on the one append-only tape. The proof checks the prior generation through enrollment and source removal, excludes an intervening allocation and identifies the precise final reference before the qualifying successor allocation. Every later cut preserves the same owner and generation, or has a strictly newer generation. A new worker claiming the just-transferred frame must enroll as the recorded recipient. [Generation and ownership proofs](book.rs)

The timing result also applies directly to two original single-epoch certificates. If distinct epochs certify the same PFN at ordered stops, the earlier allocation precedes the later source PTE removal. The later allocation is at or after the earlier stop and its clear is strictly before the later stop. A shared stop cannot certify that PFN for two distinct epochs. This follows from the original checker’s rule for physical allocation events, including events attributed to other epochs. It uses a single chronological prefix for both certificates. [Cross-cut theorem](replay.rs)

## Executable evidence and scope

The executable guard consumes the stopped event slice, the target enrollment and the active physical pins. Under an exact snapshot of the book, it agrees with the physical eligibility part of the transaction. The full transaction applies the original independent architecture and platform checks. For a quiet architectural trace the proof constructs a two-CPU witness when the physical guard passes and the stated platform conditions hold. [Guard and correspondence](guard.rs) · [Original authorization](../retired-epoch-handoff/README.md)

The compiled examples exercise two interleaved, initially disjoint workers. An additional live claim on a shared frame blocks a candidate that independently passes the single-epoch checker. A third worker later takes the first worker’s frames as its recipient and uses the same numeric lease as its predecessor. The examples reject the wrong original owner, a stale or foreign allocation position, reuse of a consumed identifier, incomplete clears and an unobserved suffix. They use the two selected services’ original 8,168-byte interval and page size, across all 256 aligned stack offsets, with distinct and repeated PFNs. Principals, event times and physical identities in the examples are model inputs. [Examples](vectors.rs)

The book starts before the participating epochs enroll. All participants must use the same observed physical-frame namespace, VMID, stage-1 translation regime and chronological event source. Equal guest PFN numbers from unrelated VMs cannot identify one frame. The release profiles are checked separately. Their single-worker lifecycle supplies no observation of multiple concurrent workers in one enclave. Its initial owner map and complete admissions must account for every relevant live worker, virtual alias and physical frame. The actual kernel milestones, their order, stable PFN/incarnation identities and every interference event must be observed faithfully. Existing requirements for the selected kernel and services, pre-handoff translation state and all alias, hardware, privileged, other-VMID, DMA and other-private-material conditions carry forward. The book records custody for authorization purposes. The OS can already have begun an allocation while its software handoff remains pending.

This route conservatively holds a simultaneously shared PFN. It has no joint-disposal operation for its multiple holders. A hold can last indefinitely. The static receipts carry no observed handoff history, production reassignment, physical erasure or bound on disposal latency. [Worker page release](../guest-worker-page-release/README.md) · [Translation assumptions](../retired-frame-translations/README.md)

## Replay

Use the Verus installation pinned by the original handoff. From the repository root, the default command compares the reproduced receipt with the frozen record.

```sh
python3 -B proof/interleaved-epoch-custody/check.py --verus "$ZDR_VERUS"
```

The checker verifies the byte-identical predecessor sources and all new articles in one strict crate, runs the compiled examples and requires semantic failures under each mutation. Sparse worktrees can use `--sources` for pinned parent files and `--out` for a separate receipt.
