# Native closed-pipe publication

The direct v5 supervisor waits for the last decoder writer, reads 1,025 bytes into fixed storage, probes for EOF with a one-byte read, and writes the authorized prefix after receipt qualification. Before publication it also returns the read length to Python, constructs a memoryview slice of that length and checks whether the length is zero. The fixed syscall demands leave the instructions inside those interpreter operations unaccounted for.

Select `--candidate-profile framed-recipient-v6` to run the native stage in either role. This profile uses the v5 client, recipient and service. It copies the stage ELF into a sealed memfd, checks its SHA-256 digest, loads the read-only executable mapping and checks the backing device and inode at each of the three entry points. Each invocation owns a zero-initialized 1,040-byte state. The source buffer, EOF probe and length field have fixed addresses within it. The Python supervisor still manages the receipt timer, sender confirmation and writer lifetime. It obtains the private width for reporting after the native publication call returns successfully. [Native adapter](native_closed_stage.py) · [Publication path](staged_dispatch.py)

| Native function | User instructions for the ordinary path |
| --- | ---: |
| Read the closed source and probe EOF | 21 |
| Test whether a nonempty source is forbidden by the receipt | 6 |
| Submit a write and check its return | 9 |

The complete ordinary path takes 36 instructions. Each interrupted read, EOF probe or write adds four. The write takes the same nine instructions on a complete, short or failed terminal return. A withheld empty source issues the zero-length write. A nonempty source with a zero receipt fails qualification before the write. The read path rejects overflow, a nonempty EOF probe or an error. The instruction counts exclude kernel execution, signal handlers, Python, libffi, timer and sender waits, and teardown. Kernel work and externally observable syscall arguments can still depend on the authorized byte length.

The proof derives the stage's native count from a successful closed-source snapshot, including when the first read returns fewer bytes than its demand. It covers submitted read, probe and write syscall cuts, completed native calls and instruction-coordinate windows up to those cuts. A capture needs matching process, PC, retry and cut evidence to assign physical retired instructions to the stage. A stage coordinate stays fixed while unrelated tasks run. The userspace count at a pending syscall gives no commitment about the number of bytes the kernel has accepted. The publication proof handles that effect separately. [Native count proof](native_stage_count.rs) · [Stopped publication](closed_publication_joint.rs)

Run `python3 -B check_native_closed_stage.py` in this directory to check the three complete instruction bodies, retry edges, syscall submission counts and their correspondence to the proof constants. Run `python3 -B -m unittest test_native_closed_stage` to exercise bounded widths from 0 through 1,024, admission and withholding, a reader closing the output pipe, malformed closed sources, and instruction mutations. The enrolled Rust decoder produces at most 256 bytes. [Checker](check_native_closed_stage.py) · [Source](closed_stage.S) · [Linux controls](test_native_closed_stage.py)

The checked-in x86-64 ELF was produced with the Amazon Linux 2023 GNU binutils build `2.41-50.amzn2023.0.5` using these commands. The source test also compares the rebuilt machine-code section under the proof image’s Debian binutils 2.44; its ELF metadata differs. The loader requires SHA-256 `df4f3aa09a625c1cbef41827c487a549203dff7fb3ddec2cf3038d711b16a830`.

```bash
as --64 closed_stage.S -o "$build/closed_stage.o"
ld -shared -z noexecstack --build-id=none -s \
    -o "$build/closed-stage-x86_64.elf" "$build/closed_stage.o"
python3 -B check_native_closed_stage.py "$build/closed-stage-x86_64.elf"
```

A signed non-debug v6 service epoch delivered `2 +` through the direct client and the native publication adapter. Replay checked the 1,025-byte read demand, separate EOF probe, common data pointer on publication, raw write return and final descriptor close. The client and service ran as separate processes on the same physical host. [Joined result](framed-recipient-fixture/standalone-loopback-v6/join.json) · [Raw capture](framed-recipient-fixture/standalone-loopback-v6/evidence.tar.gz)

A second non-debug epoch exercised a refused 65-byte cover fixture. The qualified receipt was zero, the stage's data read and EOF probe both returned zero, and the stage submitted a zero-byte write using the original data address. The recipient observed EOF and received no bytes. The three native functions still took 21, 6 and 9 user instructions. Reproduce the strict replay using the single-role cover command in the framed fixture guide with the native stage profile, the `refused65` case and this fixture's private record. [Refused cover replay](framed-recipient-fixture/native-stage-refused-cover/replay.json) · [Raw cover capture](framed-recipient-fixture/native-stage-refused-cover/cover.tar.gz) · [Cover replay arguments](framed-recipient-fixture/README.md)

## Python and libffi through publication

The v6 supervisor and native library exchange the following values. The pointer denotes the same 1,040-byte state object at all three calls in one invocation. Timers, sender confirmation and cancellation determine whether execution reaches the next call.

| Call | ctypes arguments | Signed 32-bit result visible to Python |
| --- | --- | --- |
| `stage_read` | Source file descriptor, state pointer | 0 for an accepted bounded read and EOF probe, −1 on failure |
| `stage_forbidden` | State pointer, qualified receipt as an unsigned 32-bit integer | 1 for a nonempty source with receipt zero, otherwise 0 |
| `stage_write` | Output file descriptor, state pointer | 0 for a complete terminal write, 1 for a short or failed terminal write |

The native code handles interrupted syscalls internally. Python sees the terminal status. The width first becomes a Python integer at `return self.state.used`, after `stage_write` has returned zero. Python then records the integer in the publication report. The syscall itself can already have exposed accepted bytes before that return. [Python adapter](native_closed_stage.py) · [Native machine-code check](check_native_closed_stage.py)

For fixed handles, a fixed disclosed receipt and equal reached status classes, Verus proves equality of the ordered argument and status values up to any common call-boundary stop. For any valid bounded publication with a complete write, the three statuses are zero. Two processes can use different descriptor numbers or virtual addresses. The theorem keeps those numbers explicit and requires a common handle assignment to compare their literal words. The admitted and withheld captures supply different public receipt words at the middle call. [Call-boundary theorem](native_stage_count.rs)

The replay checker selects the v6 branches of the production dispatcher and checks all three adapter method bodies, including the placement of the width access. Separate tests run both receipts at every width 0 through 1,024 using the real ctypes functions. They check the passed scalars, state-pointer identity, returned statuses and the Python wrapper opcode offsets within each outcome. A Linux protected-page test makes the payload inaccessible. EOF and a discarding output descriptor can complete. A real pipe copy into or out of that page returns an error through the native function. The test would terminate on an ordinary userspace payload dereference. [Source checker](check_native_stage_ffi.py) · [Boundary tests](test_native_stage_ffi.py)

This establishes a call-interface projection. It leaves the bodies of CPython, `_ctypes`, libffi, the GIL, the kernel and any signal handlers in the residual instruction count. Conditional equality of argument words and traced Python opcodes supplies no equality of machine retirements or wall-clock time. The tests used CPython 3.13.5 and Debian libffi 3.4.8-2 in the proof image. The signed offer authenticates the service, while the observer evidence and the local execution checks describe the client process.

## Completion-only publication

`framed-recipient-v7` uses the same sealed stage ELF and replaces the stage thread's width report with `native_write_completed: true`. The v7 Python wrapper checks the terminal native status and returns without inspecting `State.used`. A failed write raises before the thread records the marker. The marker has the same value for an empty or nonempty completed write. The qualified receipt still controls whether the write can be attempted. [Live path](staged_dispatch.py) · [Marker theorem](native_stage_count.rs)

V7 replay requires the raw staging and recipient traces. It rejects a missing marker, a marker other than the Boolean `true`, or a width embedded in the raw stage record. It obtains the byte count from the checked, EOF-terminated addressed read history. Genuine evidence uses the client answer and cover evidence uses the private addressed reference. Replay then checks the closed-source read, the independent EOF probe, and the publication syscall's byte count, return and data pointer. It joins the stage writer to the duplicated guard and the addressed reader through the observed pipe creation, descriptor operations, reads and polls. A width derived in this way exists only in the replay result. Incomplete or inconsistent evidence cannot establish completed delivery. [Replay](check_client_observation.py) · [Endpoint controls](test_completion_stage.py)

A genuine non-debug v7 epoch delivered `2 +`. The addressed stream returned one byte, two bytes and EOF. Its raw stage report recorded the constant completion marker. Replay recovered three bytes and the same machine-code gate and stage counts as v6. [Signed join](framed-recipient-fixture/standalone-loopback-v7/join.json) · [Raw evidence](framed-recipient-fixture/standalone-loopback-v7/evidence.tar.gz)

The monitored reader still branches on read returns and loops until EOF. It slices its per-read buffers, encodes their contents as hex, joins the answer and writes private evidence. These steps can vary with the delivered length. V7 also retains the actual source and publication syscall widths and kernel work. Reconstruction in a separate replay process removes one live stage-thread access. It gives no basis for subtracting the reader or report-generation work from a monitored application epoch. [Reader and report formatting](dispatcher_reads.py) · [Epoch census](retired_epoch.rs)

A separately signed refused v7 cover epoch recorded the same completion marker. The addressed read returned EOF immediately. Strict replay recomputed the qualified cover result from the fixed private record and reconstructed a zero-byte stage publication. [Refused cover replay](framed-recipient-fixture/completion-stage-refused-cover/replay.json) · [Raw cover capture](framed-recipient-fixture/completion-stage-refused-cover/cover.tar.gz)
