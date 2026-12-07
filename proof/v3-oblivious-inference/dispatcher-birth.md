# Creating the public dispatcher

The enrolled client takes 893 parent instructions from its second `pthread_create` entry to `clone3`, or 894 including that syscall. This continuation starts on the same machine immediately after the verified [dispatcher handoff](dispatcher-parent.md). The first checkpoint worker is still alive. Both public restartable-sequence settings and both prepared admission decisions are exercised. [Native replay](check_dispatcher_birth.py)

The thread library maps a second 2-MiB stack with a 4-KiB guard, protects its writable portion, blocks signals, and submits an 88-byte `clone3` structure. The first birth already installed the internal signal handler. The second replay checks the fresh, nonoverlapping mapping, the static TLS initializer and zero fill, the new heap-allocated DTV entry, the notification callback argument, and all fields of the kernel request. The first worker retains its task ID and its link to the new descriptor in glibc's in-use list. The live thread count reaches three.

On the modeled successful kernel return, the notification thread takes six instructions to glibc `start_thread`. The creator takes 34 instructions to the internal `create_thread` return. Their user-memory footprints are disjoint. Counts on either side of the syscall remain conditional on the public kernel outcomes. These windows end before the dispatcher binds itself to the notification CPU and before it publishes or waits on the release latch.

For the first worker's checked startup through the genuine Rust callback, the replay also compares its full memory footprint against the second birth. It includes the kernel user-buffer accesses, the child arena mapping and permission changes, and the TLS restartable-sequence area. No conflicting byte appears in either registration class. The second creator writes a backlink in the first worker's descriptor, but the first worker's checked startup does not read or write it. Later first-worker execution requires its own comparison.

Run using the enrolled client and kernel with the pinned native replay interpreter.

```sh
python3 -B proof/v3-oblivious-inference/check_dispatcher_birth.py \
    "$ENROLLED_CLIENT" "$ENROLLED_KERNEL" --trace /tmp/dispatcher-birth.json
```

The exported parent/child rows contain the exact PC, reads and writes for each instruction. A companion `.kernel.json` records the kernel's explicit user-buffer accesses at the signal-mask and clone requests. The new mapping and guard permissions are separately checked at their syscalls.
