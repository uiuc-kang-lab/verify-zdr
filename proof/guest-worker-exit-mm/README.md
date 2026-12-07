# The published guest kernel's worker address-space exit

For both selected service ELFs, the cancellation cut supplies an AArch64 `exit_group(0)` request. In the pinned public Nitro guest kernel, the ordinary syscall dispatch reaches `do_exit(0)` for a sole thread with no prior group exit. On the ordinary memory-release path, the kernel **clears the current task’s userspace `mm` pointer and drops a userspace reference to that same address space**. For a last user with the stack VMA still in its mapping list, the native code calls `unmap_page_range` with the VMA's exact lower and upper addresses. Every byte of the earlier 8,168-byte retired interval is in that request when the VMA contains the interval. [Machine receipt](evidence.json) · [Userspace cancellation cut](../cancelled-worker-lifetime/README.md) · [Published EIF component identity](../eif-bootstrap-identity/README.md)

| Reached ordinary case | Checked result |
| --- | --- |
| Another user of the same address space remains | The current task's `mm` is null. The address-space user count decreases by one and `mmput` returns before `exit_mmap`. |
| The exiting task holds the last userspace reference | `mmput` changes the count from one to zero. The reached `exit_mmap` uses the saved `mm` in the TLB gather and requests a full address-space VMA walk. |
| An ordinary stack VMA is visited in that walk | The original `unmap_single_vma` calls `unmap_page_range` with `[vm_start, vm_end)`. Assuming the earlier interval lies in that VMA, the checker proves inclusion for each possible byte address in `[S−11016,S−2848)`, where `S` is session SP at the connected-close call. |

The result ends at the page-range call. The earlier preservation counts apply at userspace exit-syscall entry. No byte contents after kernel entry, cleared page-table entry, absence of aliases, physical zeroing, restart isolation, or completed guest teardown are inferred. Successful teardown plus A-TEARDOWN remains the external disposition condition. [Lifecycle boundaries](../../tee/nitro/LIFECYCLE.md)

## Kernel identity and control flow

The standalone replay reads the 10,547,712-byte published AArch64 `Image` with SHA-256 `03808bbf031a6f27178b35657e6b4b8cdf11820c349396407995ceeec82ec9b9`. It checks the public Git blob ID, the bootstrap proof’s selected component, the flat ARM64 header and the 4.14.256-209.484.amzn2.aarch64 banner. It decodes all 30,965 embedded kallsyms entries, checking token boundaries, every 256th-name marker, sorted offsets and unique selected symbols. The dispatcher's actual indexed table load resolves slot 94 to `sys_exit_group`. An installation must bind these same bytes to its actual EIF and run the measured guest with the expected ordinary runtime semantics. [Image and symbol decoder](image.py) · [Public kernel](https://github.com/aws/aws-nitro-enclaves-cli/blob/536dca352e130e23bb39b6227753c91ad702048d/blobs/aarch64/Image)

The symbolic dispatch starts in the synchronous exception classifier with the worker’s original syscall argument and number, ESR reporting AArch64 SVC, and ordinary syscall-work flags clear. The compiled dispatcher passes the argument unmodified to `sys_exit_group`. On the sole-thread, previously unclaimed group-exit arm, `do_group_exit` calls `do_exit` with status zero. If this invocation progresses to either `exit_files` site, the 644-instruction control-flow graph forces it through the `current->mm` load and `exit_mm_release` call. With the loaded pointer nonnull, the graph additionally forces the clearing store and `mmput` call before either file-release site. The graph admits both outcomes of other ordinary conditionals and treats helper calls as possibly returning to their caller. Synchronous traps and jumps into the middle of a function are outside this control-flow statement. [Control-flow checker](cuts.py)

For memory transfer, a second, continuous symbolic execution starts at the required cut where the same task is recovered from SP_EL0. It follows the reached native lock, detach, reference-count and VMA paths, checking helper destinations and live arguments. All reached memory operands are checked against their symbolic object base and offset. The proof checks arbitrary positive, valid user counts on both sides of the last-user branch. On the final path it also checks the mask and fields of the actual local TLB gather, then the list head, successor load and preserved loop arguments. One machine-checked list step covers any current VMA with either a next node or a null successor. Applying this step along a finite stable list reaches the selected stack VMA at any position. A separate symbolic execution of the VMA's ordinary branch proves exact range clipping for arbitrary numeric VMA bounds and prior session SP. [Native register and memory proof](native.py)

## Runtime premises

- The guest handles this same worker’s syscall through the ordinary 64-bit exception-entry ABI. Kernel code and syscall table have their checked relative layout after normal relocation. Runtime instruction patching, syscall tracing, injected signals or other dispatch changes require independent evidence.
- The current kernel task is the worker throughout the checked calls. Helpers return ordinarily following the kernel AArch64 ABI and preserve the still-live fields, saved registers and nonaliasing native stack and object storage used by subsequent cuts. Progress to file release is conditional. Earlier accounting, notifier and other exit helpers can block or terminate the path.
- The ordinary memory-release execution requires a nonnull current `mm` equal to `active_mm`, clear core-dump state, an available task lock, and valid positive reference counts. The checked atomics allow failed exclusives followed by success, with stable protected inputs. On the final-user path the KSM, khugepaged and OOM-reaper flags tested here are clear, the locked-page count is zero, and intermediate callbacks return. Other user references yield the first row in the table.
- The VMA list is valid, finite and stable under teardown. The particular stack VMA must belong to this saved `mm`, contain the earlier interval and take the ordinary non-hugetlb branch. This article does not establish those conditions for a running process.

## Reproduce

Provide the published ARM64 `Image` above, Python 3.12, Capstone 5.0.6 and triton-library 1.0.0rc4. The checker uses the Triton Z3 and Bitwuzla backends independently. It performs static interpretation only.

```sh
python -B proof/guest-worker-exit-mm/check.py --kernel "$GUEST_IMAGE" --out /tmp/guest-worker-exit-mm.json
cmp /tmp/guest-worker-exit-mm.json proof/guest-worker-exit-mm/evidence.json
```

A sparse checkout may supply the pinned predecessor files with `--source-root`. Six negative controls change individual instructions in the proof view to test syscall-table selection, the mandatory detachment path, the clearing store, the nonlast reference count, VMA traversal and exact lower-range propagation. [Checker and fingerprints](check.py)
