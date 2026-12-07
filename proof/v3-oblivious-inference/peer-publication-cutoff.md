# The creator resumes after worker publication

The enrolled client replay follows the genuine worker through request send, authenticated 50-byte peer response, cleanup and publication. It saves the creator at the first successful clone and resumes those original registers after the worker releases the response lock at 0xa7317e. The creator and both children retain a single shared address space. The parent reads the same 40-byte native response and readiness byte, then freezes the decision at its cutoff. In the two public fixtures, the notification thread sends the admitted byte 1 or refused byte 0 to descriptor 4 and closes its timer. Changing the native datagram flags fails the replay.

| Native segment after publication | Retired user instructions |
| --- | ---: |
| Creator resumes and reaches the second clone, including that syscall | 3,360 |
| Notification child executes its clone trampoline | 6 |
| Creator resumes and freezes the worker result | 392 |
| Notification child registers its guard, sets and checks affinity, and reaches its timer read | 4,646 |
| Notification child returns from the timer read, sends one byte and closes the timer | 204 |
| **Total** | **8,608** |

The two public fixtures have identical normalized instruction and userspace load/store address traces across these segments. In this order the first worker remains parked after publication. The allocator grants the new thread its 64 MiB hint in the range released by the first worker's earlier munmap. The guard tree grows to three entries on the existing leaf. The checker uses successful modeled clone, affinity, mapping, timer and datagram outcomes. The signed runtime captures establish the sampled startup classes. Queue timing, these later outcomes and the scheduler order remain conditions of the replay. [Signed runtime captures](worker-runtime-census/README.md) · [Original worker publication](check_worker_peer_publication.py)

The Verus theorem counts physical prefixes when task projections agree with the enrolled PC tables, and accounts separately for other interleaved work. A send syscall PC and an accepted send are distinguished by the supplied syscall-grant evidence. For the registered-worker history already covered through publication, completing this suffix gives **12,430,574,765** identified client instructions plus the remaining interleaved contributions. [Physical cut proof](peer_cutoff_window.rs)

Run `python3 -B check_peer_publication_cutoff.py CLIENT KERNEL SERVICE` in the native-proof container with Triton on the module path. The `--pcs FILE` option exports the four ordered PC sequences. Run `python3 check_peer_cutoff_table.py FILE` to compare the tables with the export.
