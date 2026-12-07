# Locating an instruction within either successful 1,052-byte request wipe

The saved instruction pointer and one register uniquely determine progress within each wipe on the enrolled successful `genuine_request` path. The coordinates below use the register value **before** executing the instruction at that PC. Each wipe executes seven instructions on each of 263 iterations. The first four instructions zero the four consecutive request bytes starting at `rsp + 0x54c + counter`. [Native register and store replay](check_genuine_wipe_counters.py)

| Wipe | Register | PCs for the four stores, ADD, CMP, JNE in order | First and last loop-head index in the 4,694-instruction caller | First and last loop-head index in the 4,982-instruction composed table |
| --- | --- | --- | --- | --- |
| Before writing the frame | RCX | `a796a0 a796a8 a796b0 a796b8 a796c0 a796c4 a796cb` | 879, 2,713 | 1,167, 3,001 |
| During final cleanup | RAX | `a799f0 a799f8 a79a00 a79a08 a79a10 a79a14 a79a1a` | 2,841, 4,675 | 3,129, 4,963 |

All indices are zero-based and all PCs are hexadecimal linked virtual addresses. For iteration `j` from 0 through 262 and instruction phase `p` from 0 through 6, the index is `first + 7*j + p`. At the stores and the ADD (`p ≤ 4`), the register contains `4*j`. At the CMP and JNE (`p ≥ 5`), it contains `4*(j+1)`. Thus the loop-head counter ranges from 0 through 1,048. Both loops exit with 1,052 in the counter. For a sampled PC, its column position gives `p`. Dividing the counter by four and subtracting one for phases 5 and 6 recovers `j`. A valid decoded counter is a multiple of four in the phase's range.

The checker compares both loop windows against the certified exclusive and composed PC schedules, including their reset, alignment instruction and exit. It executes the linked machine instructions from an arbitrary initial counter and arbitrary request bytes, checking the register before each instruction and the address, width and value of every store. Doubling the ADD stride fails the counter check. Moving one byte store to its neighbor fails the address check while preserving every PC and counter. The proof concerns the ordinary two wipes. An actual sampled prefix requires an authentic thread-specific register snapshot with a known instruction boundary and executable load bias. [PC table](genuine_pc_table.rs) · [Caller accounting](genuine-request-count.md)

```sh
python3 -B proof/v3-oblivious-inference/check_genuine_wipe_counters.py "$client"
```
