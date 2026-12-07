# Startup instruction grants on Linux x86-64

The runner enforces a count-indexed schedule on the first 11 instructions of the enrolled framed client (SHA-256 `f9550dd6511e341c7745272b60d0467ba2779dbeb10ab2cd2663ff69d57933be`). A public decision table receives only prior cumulative counts. It can stop or grant up to the end of the reviewed straight-line path. The tracer independently checks instruction encodings, the direct call target and exact stop PCs. The child has one task and a closed pipe containing the existing admitted or refused 65-byte record. The tracer checks that all 65 bytes are still in the pipe at the end. The experiment stops before libc initialization, authentication or a private read.

The runner forks its own task, traces it from before exec, hashes the open executable, checks the executed inode and live executable digest, verifies the live stub bytes, and consumes the successful exec syscall-exit stop at the original entry PC. Subsequent instructions contain no syscall, REP, signal handler or conditional branch. In step mode each instruction requires a checked TRAP_TRACE at its unique successor. In breakpoint mode the single hardware execute breakpoint traps before the instruction at the requested boundary. An unexpected stop fails the run. Extending the instruction ordinal to a span containing REP needs a retirement rule for partial iterations and interruptions. A span crossing syscalls needs explicit entry, exit and restart accounting.

## Counter fidelity

Each parked control opens a new disabled, pinned task-specific hardware-instructions event for the stopped child, enables it, disables it without resuming the child, reads value/time-enabled/time-running, and closes it. Each grant then opens and enables a fresh event with the same settings, resumes to the checked stop(s), disables the event with the tracee stopped, reads it and closes it. In breakpoint mode the setup precedes opening the grant counter and disarming follows the checked trap while the child remains stopped. Events follow the task across CPUs, exclude kernel, hypervisor and guest execution and have no inheritance. The tracer has a separate task ID. Every positive sample requires enabled time equal to nonzero running time. The parked event can have zero scheduled time.

The archived host run covers eight fresh execs per arm per method per policy, alternating arm order between repetitions. Across 96 execs every requested boundary was reached, all 512 parked controls counted zero, and every one of the 512 grant counter deltas differed from the instruction ordinal. For the single 11-instruction grant all 16 step-mode executions returned 22 and all 16 breakpoint-mode executions returned 12. One step-mode unit grant returned 3 and the other unit grants returned 2. These are observations from one host and kernel. They provide no statistical independence assumption or count correction. The exact cause of the excess remains unestablished.

## Reproduction

Run from this directory with a local copy of the pinned client. A Linux host with permission to trace its own child, configure x86 debug registers and open pinned task-specific hardware counters is required for fresh collection.

```sh
python3 startup_count_grants.py --client "$CLIENT" --repeats 8 --output /tmp/grants.json
python3 startup_count_grants.py --replay startup-count-grants-fixture.json
python3 -m unittest test_startup_count_grants
```

Adding `--require-match` rejects this archive. Archive replay validates consistency and experimental coverage under the local collector trust assumption. The evidence is unsigned. Neither the current enrolled Nitro scheduler nor a scheduler covering the entire application has been qualified by this host experiment. The comparison concerns counter readings while traced. Measurements during untraced execution and the cost of other tasks require separate evidence.
