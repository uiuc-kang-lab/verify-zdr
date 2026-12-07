# Notification thread startup through its timer read

On the dispatcher-first schedule, the enrolled client takes 3,262 notification-thread instructions from glibc `start_thread` to the release-timer `read` syscall. Successful restartable-sequence registration adds 29. The counts include the syscall instruction and stop before the kernel returns any timer data. Admitted and refused preparations follow the same instruction PCs and per-instruction load/store addresses and widths in both classes. [Native checker](check_notification_start.py)

| Boundary | Registration disabled | Registration enabled |
| --- | ---: | ---: |
| Notification callback entry | 2,429 | 2,458 |
| Affinity function entry | 2,919 | 2,948 |
| Dispatcher entry after successful readback | 3,180 | 3,209 |
| Timer wait entry | 3,189 | 3,218 |
| Release timer read issued | 3,262 | 3,291 |

The first genuine worker has taken zero user instructions since birth. The parent returns from the first creation and runs alone until it creates the dispatcher. After the second successful clone, only the dispatcher runs. Its six-instruction trampoline ends at the entry point for this table. In particular, the parent has yet to resume after the second clone. This schedule keeps the process-wide destructor key and new worker arena in their checked initial states. The native replay follows the actual `v3-notify` name through `PR_SET_NAME`, the accepted process-local heap mapping, and the genuine second thread's task ID and closure established at birth. [Second creation](dispatcher-birth.md)

The dispatcher starts on CPU 0 and requests a 128-byte mask containing only CPU 1. Its successful `sched_getaffinity` result supplies one 64-bit word containing just CPU 1. The checker follows the compiled 128-byte population count and membership test, including eight register-only SSE2 `PSADBW` instructions. The pinned Triton build lacks that opcode. The checker implements its two eight-byte unsigned absolute-difference sums for those exact eight instruction encodings and compares the low 128-bit results against native x86-64. A separate sentinel checks that the model preserves the upper register bits. It then verifies the observer, dispatcher and timer arguments until the pending eight-byte read on timer descriptor 6. Negative controls exercise a two-CPU readback, the wrong singleton CPU, a changed thread-naming operation and a changed requested mask.

The kernel contract supplies successful task registration, allocation, signal and affinity outcomes, including updated CPU-ID fields on the modeled registered task's migration. The proof ends with the timer request outstanding. Timer completion, latch publication, subsequent notification delivery and races with a concurrently initializing worker require further evidence.

Use the pinned replay interpreter with a local C compiler for the small native SSE2 cross-check.

```sh
python3 -B proof/v3-oblivious-inference/check_notification_start.py \
    "$ENROLLED_CLIENT" "$ENROLLED_KERNEL" --trace /tmp/v3-notification-start.json
```

The physical count theorem accepts a capture at any instruction visit on this dispatcher-first path. From authentication through issuance of the timer read, it charges 12,430,534,885 client instructions with registration disabled or 12,430,534,914 with registration enabled. The observer also includes all interleaved enrolled work outside the three selected lifetimes. The read's retirement does not imply that the deadline elapsed. [Application count](notification_wait.rs)
