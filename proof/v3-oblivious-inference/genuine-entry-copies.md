# Authenticated session copies in the framed client

The successful authenticated entry in client ELF `f9550dd6511e341c7745272b60d0467ba2779dbeb10ab2cd2663ff69d57933be` calls the same glibc IFUNC twice. The first CALL at `0xa79ed6` copies **283** bytes from main-frame offset `0x98` to `0x2c0`. The second at `0xa7a011` copies **304** bytes from `0x2b8` to `0x90`. The main prologue aligns RSP down to 64 and subtracts a multiple of 64. The synthetic stack address in the existing caller-only checker is used solely for its external copy contract. [Authenticated entry replay](check_genuine_entry.py)

For a common public implementation, both executions have the same ordered instruction PCs and the same frame-relative or ELF-relative data addresses and widths, for arbitrary independent session bytes. The table counts each interior from its first instruction through its RET. The two CALL instructions belong to the caller. Loader initialization and resolver execution precede this window.

| Linked memcpy implementation | 283 bytes | 304 bytes |
| --- | ---: | ---: |
| ERMS | 12 | 8 |
| AVX512 no-vzeroupper | 26 | 26 |
| AVX512 unaligned | 26 | 26 |
| AVX512 unaligned ERMS | 28 | 28 |
| EVEX unaligned | 49 | 61 |
| EVEX unaligned ERMS | 51 | 63 |
| AVX unaligned | 50 | 62 |
| AVX unaligned ERMS | 52 | 64 |
| AVX unaligned RTM | 53 | 65 |
| AVX unaligned ERMS RTM | 55 | 67 |
| SSE2 unaligned | 85 | 85 |
| SSE2 unaligned ERMS | 87 | 87 |
| SSSE3 | 110 | 110 |

The ERMS row counts a completed uninterrupted REP MOVSB as one decoded instruction. It transfers exactly 283 and 304 elements, respectively. The element-expanded traces have 294 and 311 steps. Translating either convention to a hardware retired-instruction event requires the PMU's semantics, including the treatment of interrupts, faults and restarts.

Both call sites use the loader-resolved IRELATIVE slot at ELF offset `0xeacaf8`. The static IFUNC checker exhausts its possible targets, and native replay supplies a public loader-feature witness for each. A feature witness establishes resolver reachability under its word values. Selecting the row for a particular hardware epoch requires its effective glibc dispatch state. The signed diagnostics do not record that state.

The certificate assumes a supported selected ISA, ordinary successful memory accesses, DF clear and execution outside a hardware transaction. It quantifies over 64-aligned public frame bases from `0x1000000` through `0x7ffffffff000` with disjoint mapped ELF data and live frame. It assumes unsigned glibc thresholds `__x86_rep_movsb_threshold`, `__x86_shared_non_temporal_threshold` and `__x86_shared_cache_size_half` each at least 304. The SMT checks cover all such frame and tuning values. The checker verifies each next PC, each load/store address and width, and the identity of every copied byte including overlap among individual vector transfers. The output traces express globals as ELF offsets, and stack data and the return-address slot as frame offsets. This certifies architectural instruction and operand schedules. Cache behavior, wall time, faults, and asynchronous interruption require additional execution assumptions.

Run the checker inside the pinned proof image with the enrolled client as its argument. Add `--trace-out /tmp/session-copies.json` to export the two ordered traces for each of the 13 libc implementations. The digest of their canonical JSON representation excluding the terminal newline is `70d931a91ee147f0508b8c726bfe2c089de76a44b2bfe1aac4315a775eee364e`. Three independent controls change a caller's copy length, shift a redundant vector store, and shift the final vector store. The redundant change preserves every PC and the complete payload, but changes the ordered address certificate. The final change corrupts the copied payload. [Native copy checker](check_genuine_entry_copies.py)

## Contribution at an application stop

The retirement proof now separates these two copy invocations from the remaining user instructions. It matches the ordered PCs of the authenticated thread and the saved return site for every copy instruction. The caller contributes both CALL instructions. The copy interiors end at their RETs. The procedure checks that the call and return sites occupy the required positions in each of the 22 successful public entry schedules. Other threads may interleave. Their work stays in the application count. [Retirement split](entry_copy_window.rs) · [Native entry joins](check_entry_schedule.py)

For a faithful capture from authenticated entry to the first 65-byte read, the checked subtotal is the entry count plus the selected implementation’s copy-pair count plus 92 at syscall submission, or plus 152 at successful return. With a 12-digit cutoff in a later second this gives 385–585 at submission, or 445–645 at return, across the certified implementations. These ranges omit the clock, environment lookups, deallocation and other tasks. The bounds use the completed architectural REP convention described above.

For a cut inside either copy, a last-retired PC and its verified return site restrict the local count to the positions at which that PC occurs in the selected native schedule. Among 1,436 positions across the 26 schedules, 950 are unique given the implementation, invocation and PC. For example, in the second SSSE3 copy, PC `0xdc6b80` permits exactly 31, 46, 61, 76 or 91 completed copy instructions. The observations needed to identify these positions are privileged proof witnesses. The game exposes only cumulative counts to the host. [PC tables and replay](check_entry_copy_table.py)

```sh
python3 -B check_genuine_entry_copies.py "$client" --trace-out "$trace"
python3 -B check_entry_copy_table.py "$trace" --stop 0xdc6840 2 0xdc6b80
```
