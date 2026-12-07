# Concurrent worker startup and dispatcher construction

The checkpoint worker can progress from glibc `start_thread` to the genuine Rust callback while its parent constructs the notification dispatcher. On the qualified successful execution, neither continuation writes a byte read or written by the other. The complete 2,438-instruction parent continuation and 2,348-instruction child continuation can therefore interleave at any instruction boundary. With child restartable-sequence registration enabled, the child executes 2,377 instructions and the same result holds. [Paired native replay](check_startup_conflicts.py)

Both projections start from the child checker's loader, TLS and allocator state before authenticated entry. The checker repeats them with admitted and refused symbolic prepared inputs. It examines every byte of every architectural load and store. They share 61 read-only bytes with registration disabled and 69 with registration enabled. It separately checks the parent's earlier return from `clone3` and its new worker stack reservation. [Verified worker birth](checkpoint-worker-clone.md) · [Parent handoff](dispatcher-parent.md)

The memory check includes the parent's signal-mask read and affinity-mask write. It reserves the child's robust-list head as a read, checks the read supplying the child's signal mask, and conservatively reserves the full 32-byte restartable-sequence area at child TLS minus 256 for kernel reads and writes. Each thread's accesses exclude the other thread's restartable-sequence area throughout. The parent touches no byte in the 128-MiB address range used by the child's arena allocation, protection and partial unmap. Negative controls introduce one-byte conflicts with the parent's kernel-read and kernel-written buffers.

The checker renders the union of native writable bytes into a Verus ownership table and requires a byte-for-byte match with the checked-in table. It reserves both TLS restartable-sequence regions. The verified theorem allows both siblings to read common immutable data, preserves all bytes outside each writer's region, and derives identical local register states, combined memory and total step count for every rescheduling with the same ordered local operations. Applying it to an ISA step requires that step's result to depend only on visible bytes and its writes to stay within the owner's region. The native replay checks operands under the pinned semantics and syscall contracts. [Rescheduling theorem](startup_memory.rs) · [Enrolled ownership table](startup_write_table.rs)

This establishes architectural memory independence for the stated successful syscalls, public CPU selection and successful allocation away from existing mappings. Allocator contention from a third thread, signals, microarchitectural timing, physical scheduling probabilities and the worker's subsequent Noise operation or second thread's birth lie outside this comparison.

Run under the same pinned Triton interpreter and enrolled input images used for the two continuations.

```sh
python3 -B proof/v3-oblivious-inference/check_startup_conflicts.py \
    "$ENROLLED_CLIENT" "$ENROLLED_KERNEL" --frontier /tmp/worker-startup-footprints.json
```
