# First worker with the Rust alternate signal stack enabled

The pinned client's first worker reaches its original Rust callback at `0xa73de0` with the captured service descriptor, session, 1,052-byte wire buffer and admission bit intact. For each public restartable-sequence setting, the admitted and refused replays produce identical instruction and user-space load/store address traces.

| Retired user-space segment | Registration disabled | Registration enabled |
| --- | ---: | ---: |
| Parent from pthread entry through first clone3 | 996 | 996 |
| New child trampoline | 6 | 6 |
| Child from glibc startup to Rust guard registration | 3,539 | 3,568 |
| Child from guard registration to callback entry | 240 | 240 |
| Total | 4,781 | 4,810 |

The local Rust-entry probe observed main thread ID 1, a guard registry with one entry keyed by FS−56, minimum signal stack size 3,632 and a 4,096-byte page. It also observed EVEX mempcpy and strchrnul. Setting the main thread ID to the observed value executes two additional instructions before guard registration and two within it. [Runtime-class probe](check_worker_runtime_class.py)

The replay retains the original registry entry with 40 symbolic bytes and checks that the new record stores the worker's key, guard bounds and TID. It checks five successive kernel calls for the new worker. The worker obtains its TID, queries an initially disabled alternate stack, maps three fresh pages, protects the first page and installs the remaining 8,192 bytes as its alternate stack. Two altered binaries must fail the registered-guard and installed-stack checks respectively. [Enrolled instruction replay](check_worker_altstack.py)

Run `python3 -B proof/v3-oblivious-inference/check_worker_altstack.py CLIENT KERNEL` in the pinned Triton environment. The optional `--trace PATH` writes the per-instruction trace for both registration settings. Counts end immediately before the first callback instruction. The replay assumes the qualified prepared client state, modeled address placement, successful kernel operations, a free registry lock and uninterrupted worker progress after birth. The runtime probe samples the local host. Deployment-wide coverage still requires guest runtime evidence and accounting for interleaved tasks.
