# Continuous authenticated client execution to the first input read

The enrolled genuine framed client reaches its first input-read instruction at ELF offset `0xdb4ec5`. The replay starts at authenticated return `0xa79e93`, enters `genuine_request` and continues on the same machine through native frame-pipe validation, stdin initialization and reader entry. It checks the unsigned 65-byte read size, input descriptor alias, destination at `rsp+192`, and all six saved return addresses checked by the deployed signed diagnostic. The pending read has not executed at this cut. [Native replay](check_auth_first_read.py) · [Diagnostic call-stack check](preauth-census/probe.c)

| State at authenticated return | Through genuine dispatch | Handler through pending read | Total |
| --- | ---: | ---: | ---: |
| Warm statx support, deadline free misses the tcache key | 1,831 | 1,655 | 3,486 |
| Warm statx support, deadline free matches the key | 1,864 | 1,655 | 3,519 |
| Cold statx support, key miss | 1,831 | 1,656 | 3,487 |
| Cold statx support, key match | 1,864 | 1,656 | 3,520 |

Both session success tags give the same ordered PCs and guest-user loads and stores within each row, with symbolic session contents. The warm route skips the one store that caches a successful statx result. An earlier successful statx on the public policy descriptor appears in both signed transcripts, although the transcripts omit that operation's calling function. The public allocator fixture has two valid, safe-linked, class-zero tcache nodes in one main arena. This supplies the parsed frame-descriptor allocation after the role lookup. On a deadline-key match, glibc walks the one node remaining at that point. Cold stdin initialization allocates its buffer from a pre-existing arena top. The lookup, free, parser, loader-selected memset and buffer allocation all run through their enrolled machine instructions. [Authenticated prefix](check_complete_auth_entry.py) · [Allocator class analysis](genuine-entry-dealloc.md)

Four syscall instructions complete before the pending read. The first duplicates the write-only frame descriptor 7 with `F_DUPFD_CLOEXEC` and minimum 3, obtaining 3 in the witness. `F_GETFL` returns the write-only flag, then successful `statx` returns FIFO metadata for that descriptor. The last completed syscall duplicates stdin at minimum 3, obtaining 4. The pending read uses that returned alias. The checker compares all five syscall numbers, descriptor classes and outcomes with the last five rows of both archived reports. The signed diagnostic records descriptor classes, excluding raw descriptor numbers and exact returned statx contents. Fresh cryptographic verification of both archives runs through the separate signed-census checker. [Archive verification and descriptor refinement](check_startup_descriptor.py)

These are completed userspace instruction counts for the specified machine state. The syscall return values and FIFO metadata are an explicit public kernel witness. Kernel execution between syscall entry and return, faults, asynchronous intervention, loader selection, the actual deployed arena and clock calibration remain outside these counts. The signed archives establish the syscall suffix on two real epochs. They contain no instruction counter, allocator snapshot or per-instruction timestamp that could select a table row for an arbitrary epoch.

Run `python3 -B proof/v3-oblivious-inference/check_auth_first_read.py CLIENT BZIMAGE --statx-state warm --pc-sequences warm.json --check-verus-table` in the pinned Triton environment. Select `cold` for the alternate statx witness. The optional JSON contains complete `miss` and `match` PC arrays, with the four returning syscall instructions included. Three semantic mutations change a duplicate's minimum, the descriptor forwarded to read and the statx mask. Each must be rejected at the corresponding syscall check.

## Successful private record handoff

For a successful full 65-byte read, a further **269 user instructions** reach the CALL to `prepare` at `0xa794f1`. This includes retirement of the pending read syscall and successful close of the same descriptor. The linked shared syscall instruction occurs at offsets 1 and 103 in this suffix. The suffix has the same ordered PCs, load addresses and store addresses for every 65-byte record in the qualified SSE2 layout, including records whose first byte exceeds the admitted length. At the CALL, the verifier checks all 65 symbolic bytes at the actual input pointer and all 2,232 zero-initialized bytes across the body, template and ID scratch regions. Changing the source offset of a four-byte copy fails the record-equality check. [Continuous read and private handoff](check_auth_record_handoff.py)

From authenticated return, the four qualified local totals through this CALL are 3,755 or 3,756 for the allocator-key miss and 3,788 or 3,789 for the match, with the smaller value in each pair for warm statx. These counts assume an already sealed 65-byte input, successful kernel returns, and the same public layout and runtime choices as the preceding replay. The prepare function then implements the private admission and encoding work. Its instructions are outside this count.

```sh
python3 -B check_auth_record_handoff.py "$client" "$guest_bzimage"
```
