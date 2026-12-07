# Host adapter task lifetimes

The collector launches a fresh child, stops it before its first exec, and asks Linux for fork, vfork, clone, exec and terminal-exit events for that task and its traced descendants. It uses ptrace event stops and `waitpid(__WALL)`. Each birth records the creator's observation-local birth number, the new TID and its kernel start tick. The host boot ID and PID namespace inode identify the kernel namespace. The trace contains numeric lifecycle metadata and a digest of a fresh public challenge. [Collector and replay](host_task_lifecycle.py)

An exec preserves the existing lifetime. A creator can exit while its descendant continues. The terminal wait status must match the earlier kernel exit notice for the same lifetime. Reusing a TID requires a new birth after the previous lifetime ended. Replaying the tree returns unknown for an unobserved task or a mismatched TID and birth. A background classification would require independent evidence. An exec that takes over another thread's TID or an unsupported group stop makes collection fail. [Scope model](two_guest_retirement.rs)

The Linux kernel's tracing behavior and the operator's event log are trusted for this observation. Fork-family creation with `CLONE_UNTRACED`, or delegation of work to a daemon already running outside the collection root, requires separate evidence. The signed challenge joins the launch to the recipient completion and service offer. Nitro does not sign the host's creator edges. Tracing also changes scheduling. This evidence supplies neither retired instructions nor elapsed-time equality.

## Capture and replay

Run from the already-authorized host account, with the normal adapter command and arguments after `--`. Direct the lifecycle file to a fresh pathname outside the run directory. The collector sets `V3_HOST_LIFECYCLE_CHALLENGE` only in the new child. The enrolled host adapter uses it as the public completion challenge and records its own PID. The capture finishes after all tracked descendants have exited.

```sh
p=proof/v3-oblivious-inference
python3 -B "$p/host_task_lifecycle.py" capture "$lifecycle" -- python3 -B "$p/recipient_pair_host.py" "$service" "$guest" "$identity" "$run" --extra-cpus "$extra" --selector 0
python3 -B "$p/host_task_lifecycle.py" check-epoch "$lifecycle" "$run" "$identity" "$recipient_verifier" "$service_verifier"
```

The signed replay checks the pinned verifiers, both enclave identities, service transcript, completion, resource restoration, public challenge and collection root. The separate CPU-only test runs the production forwarding function over local socket pairs, with real peer processes, two forwarding threads, an exec and terminal waits. Synthetic controls cover reuse of the same TID within one kernel tick and unresolved parentage. [Tests](test_host_task_lifecycle.py)

## Host-user instructions at terminal exit

Pass `capture --count-user` before the output pathname to enable one pinned counting event per task. The collector uses Linux x86-64 `PERF_TYPE_HARDWARE / PERF_COUNT_HW_INSTRUCTIONS` with inheritance disabled, `cpu=-1`, and kernel, hypervisor and guest execution excluded. It enables each event while its task is stopped, before the first `PTRACE_CONT`. It disables and reads the event at the kernel's final `PTRACE_EVENT_EXIT` stop. The later terminal wait must confirm the kernel's exit status. An absent, duplicated, truncated or multiplexed reading invalidates the record. The replay sums each lifetime once under the Linux PMU semantics. The `enabled_ns` and `running_ns` fields qualify counter availability.

For the application root the observation starts at the initial launch stop before exec. Its subsequent pre-exec wrapper instructions are included. Instructions retired in the tracer process or the root's wrapper before the initial stop are outside this subtotal. A traced newborn starts counting before its first resume. The terminal bound assumes the kernel finishes an exit from its final ptrace exit stop without returning to user instructions. This produces a host-tree subtotal at the terminal cut. Intermediate cuts, guest execution and host work performed by pre-existing tasks still require evidence.

## Signed hardware observations

A fresh admitted v2 run recorded 28 host task lifetimes, 27 creator edges and 11 exec events. Every task exited with status zero. The trace joined to the enrolled service and recipient through the signed challenge and the host adapter's root PID. It contains lifecycle events only. [Admitted trace](recipient-pair-v2-fixture/traced-admitted/host-lifecycle.json) · [Signed-epoch join](recipient-pair-v2-fixture/traced-admitted/host-lifecycle-replay.json)

A fresh refused v2 run counted **94,747,553,278 host-user instructions** over all 28 observed lifetimes, each with positive and equal enabled/running times and a matched zero-status exit. The largest single lifetime contributed 88,425,945,389 instructions. The trace identifies it by birth and TID and records no program or argument strings. [Refused counter record](recipient-pair-v2-fixture/counted-refused/host-lifecycle.json) · [Signed-epoch join](recipient-pair-v2-fixture/counted-refused/host-lifecycle-replay.json)

A second counted run on the admitted fixture yielded **94,751,230,944 host-user instructions** across 28 lifetimes. It exceeded the counted refused run by **3,677,666** instructions, about 0.0039% of the host subtotal. The admitted root retired 3,680,780 more instructions than the refused root, while the other tasks together retired 3,114 fewer. Both runs used the same host boot, PID namespace and pinned-event profile. They used fresh challenges and four distinct signed guest lifetimes. These are terminal measurements of two executions; determining which operations caused the difference requires further evidence. [Admitted counter record](recipient-pair-v2-fixture/counted-admitted/host-lifecycle.json) · [Signed counted comparison](recipient-pair-v2-fixture/counted-host-comparison.json)

To verify both signed runs and reproduce the difference, use the pinned completion verifier and the enrolled Qwen service offer verifier.

```sh
archive=proof/v3-oblivious-inference/recipient-pair-v2-fixture
python3 -B proof/v3-oblivious-inference/host_task_lifecycle.py check-counted-pair "$archive" \
  "$archive/guest-image.json" "$recipient_verifier" "$service_verifier"
```

The proxy birth and first teardown fork also bound the exchange itself. In the counted fixtures, nine lifetimes totaling over 91 billion host instructions finish before the proxy is born. Three relay lifetimes are fully enclosed, and nine other tasks can contribute unknown partial counts. [Exchange bounds and signed replay](host-exchange-envelope.md)
