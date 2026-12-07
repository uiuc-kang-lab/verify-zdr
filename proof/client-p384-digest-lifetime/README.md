# The ECDSA digest scratch survives group-order inversion

The selected ARM64 ECDSA verifier obtains four 24-byte BIGNUMs in one scratch pool. Its third slot, at bytes **[48, 72)**, is initially empty. The accepted callback passes its second slot to group-order inversion, then passes the original third slot to `BN_bin2bn`. Under the ordinary successful arithmetic and memory conditions below, all 24 bytes of that third slot are still zero at the import. The two signature imports and this digest import therefore retain their combined upper bound of **five libc malloc requests and 192 payload bytes**. This bound covers the three imports themselves. The arithmetic performed between them has its own allocation costs. [Initial native pool](../client-p384-context-pool/README.md) · [Native input imports](../client-p384-signature-input/README.md) · [Receipt](evidence.json)

| Physical width of accepted scalar s | Borrowed pool slots, in order | Maximum active slots | Maximum active frames |
| --- | --- | ---: | ---: |
| 1–5 words | 4 for the exponent, 5 for input encoding, 5 again for final decoding | 6 | 5 |
| 6 words | 4 for the exponent, 5 for final decoding | 6 | 4 |

Slot numbers start from zero. The four-record caller frame stays active throughout. The short encoding's integer-product helper opens another frame with zero borrows. The two uses of slot 5 occur in separate frames and may retain different limb backing and capacity. Both routes return with the original four active records and the original single frame. [Native context execution](frames.py)

## How preservation was checked

The checker records calls during independent re-executions of the pinned inverse wrapper, exponentiation schedule, forward conversion at all six positive widths, and final conversion. It checks the branch-and-link instruction at each resulting context service site. The two SMT solvers then execute the original `BN_CTX_start`, `BN_CTX_get`, `BN_zero_ex`, `BN_CTX_end` and null `BN_CTX_free` paths against the same pool and frame-index memory. They verify the returned pointers, saved counts, cursor, remaining capacity, actual effective addresses and restored depth. Context services never read or write any descriptor in the caller's occupied prefix. Between borrows, the checker assigns the entire returned descriptor arbitrary new contents. It also replays the two routes at every initially occupied single-block prefix from one through fourteen. [Route extraction](routes.py) · [Execution and interval checks](frames.py)

The original inverse wrapper's native non-stack stores during exponent construction target the borrowed exponent or its limbs. The fixed-window replay checks that all 486 six-word products receive limb inputs and outputs inside the private 1,792-byte stack table at each of the four permitted alignments. The input encoder writes to its output on that stack and its borrowed temporary. The final decoder copies into its own temporary and reduces into the original second slot. The proof checks separate intervals for the three permitted pool destinations and for writes within another owned allocation or stack frame. It reruns the ordinary moving `bn_wexpand` interface for each live top below twelve words. The exact linked memset and cleanse are run on the table. Both the vector memset and the path for an enabled 64-byte DC ZVA block are checked. [Inverse wrapper](../client-p384-inverse/README.md) · [Fixed window](../client-p384-inverse-window/README.md) · [Encoding](../client-p384-mont-encode/README.md) · [Decoding](../client-p384-mont-decode/README.md) · [Six-limb product](../client-p384-mont-product/README.md) · [Growth](../client-p384-blind-growth/README.md)

The caller replay starts after the initial pool setup. It executes the group-order getter, imports the accepted read-only scalar gate, checks the operands and return of inversion, and executes the subsequent order bit count with both settings of the constant-time flag at physical top and capacity six. The success cut is the actual `BN_bin2bn` entry with the original digest pointer, length 48 and block+48 destination. A failed inversion goes to the ECDSA error branch before digest import. Its intermediate arithmetic footprint is outside the successful lifetime theorem. [Scalar gate](../client-p384/SCALARS.md) · [Order object](../client-p384-order/README.md)

## Conditions and observations

The release profile must select the recorded ARM64 ELF, ordinary group method, valid six-word order context and a normalized scalar strictly between zero and the group order. The native arithmetic leaf footprints apply on their checked physical layouts and aliases. These include valid aligned stack and operand storage, live and disjoint pool, frame array and limb allocations, in-bounds backing after growth, and the stated copy, allocation, release and ABI contracts. A successful DC ZVA path also requires permission to execute that instruction. The lifetime result removes the independent condition that the complete inversion preserves the digest. Its remaining memory premises concern the local operand, backing and service contracts at the lower operations. Verification of the general allocator and every possible native memory layout remains separate.

Both QEMU CPU profiles ran 42 public inversions with a fresh four-record pool for each invocation. The native harness verified that all 24 digest bytes were zero before and after each call, checked the context counters, and returned the actual inverse for comparison with host modular arithmetic. A separate replay of the six archived signatures on each CPU observed the initial pool pointers, every expected scratch borrow and return during inversion, and the digest pointer at its real import. These runs exercised the original ELF and its allocator. Five counterchecks cover a wrong native borrow stride, erased frame save, inversion writing to the digest slot, a changed digest argument, and overlap in the mathematical write-range theorem. [Native fixture](public.c) · [Trace checks](native_trace.py)

Replay from the repository root with the pinned client, Triton, Capstone, LLVM 19 AArch64 disassembler, Z3, Clang, Rust LLD and QEMU. Supply `--source` when using a sparse checkout.

```sh
python3 -B proof/client-p384-digest-lifetime/check.py /path/to/selected-client \
  --solver /path/to/z3 --clang /path/to/clang --lld /path/to/rust-lld \
  --qemu /path/to/qemu-aarch64 --tmpdir /dev/shm \
  --check proof/client-p384-digest-lifetime/evidence.json
```
