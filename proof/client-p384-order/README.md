# P-384 order width in the selected ARM64 client

The pinned native ECDSA callback obtains a **384-bit** group order. For the Rust verifier’s 48-byte SHA-384 input it calls `BN_bin2bn` with the original pointer and all 48 bytes, and bypasses `BN_rshift`. This discharges the width premise used in the existing scalar-callback equation. The selected client SHA-256 is `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`. [Prior callback proof](../client-p384/SCALARS.md) · [Curve selection](../client-p384/README.md) · [Evidence](evidence.json)

| Native path | What the checker establishes |
| --- | --- |
| Named-curve construction | The lookup for NID 715 selects the linked 324-byte curve record. The constructor passes six consecutive 48-byte fields to the importer. The final field starts at `0x23b4f0` and equals the complete unsigned SEC 2 order. The ordinary generator path copies that order into the returned group’s BIGNUM at offset 16. The cleanup frees the temporary order. |
| BIGNUM import and copy | The 653 native instructions executed for this public unsigned import produce the six expected little-endian limbs, top 6 and sign 0. Four symbolic `BN_copy` paths check the exact memcpy addresses and length, preservation of the logical top and sign, and a destination capacity sufficient for the copy. Source flag 4 selects the entire allocated capacity. |
| Key attachment | The normal `EC_KEY_set_group`/duplicate/copy path transfers the source order to the duplicate’s own order slot. The linked getters recover the duplicate from key offset 24 and its BIGNUM from group offset 16. The source uses the ordinary Montgomery method, a generator, a Montgomery context, the 20-byte seed and precomputation type zero. |
| Width and callback | The top limb is `0xffffffffffffffff`. For any stable normalized BIGNUM of this shape, the ordinary return reads limb 5 and returns 384. With flag 4 set, induction covers every signed-int allocation capacity from 6 to 2,147,483,647. The native reads its reported capacity, visits only indexed words in that allocation and returns 384 even with arbitrary padding limb values. Neither path writes memory or modifies SP or X19–X30. The callback preserves its 48-byte length across both signed width comparisons. |

The induction checks the actual 42-instruction loop body in three cases. Before index 5 the accumulator rises by 64 for each limb. At index 5 the all-ones top limb contributes 64 and sets the mask. Later limbs contribute zero. In every case the index advances by one, and the decoded branch exits exactly at the capacity. The prefix establishes the initial invariant and the suffix returns the accumulated value. The proof requires a readable, nonwrapping allocation for that capacity. It permits arbitrary values for unrelated flag bits. [Instruction and solver checks](width.py)

The constructor and copy path checks use successful, ABI-framed contracts for allocation, capacity expansion, byte copying and ancillary OpenSSL operations. Those operations include field/group and point construction, Montgomery context handling, the method-specific group copy, seed/OID bookkeeping and freeing disjoint temporaries. The scalar predecessor binds the callback’s group and operand registers across inversion. The symbolic statements model AArch64 with Triton and require satisfiable entry conditions and an unsatisfiable counterexample query. They rely on the machine decoder and SMT solver. Signature validity, the numerical modular operations and runtime deployment have separate proofs or assumptions. [Native binding checks](binding.py) · [Checker](check.py)

The QEMU fixture invokes the actual linked constructors, key attachment, getters, width routine and copy routines on the same public curve. On both `max` and `cortex-a53`, the constructed group, attached duplicate, independently copied order and a flagged clone contained all six expected limbs and reported 384. Their capacities were six, with flags 1, 1, 1 and 5. The fixture also checks the ordinary group shape used by the duplicate cut. It handles public curve parameters only. Four single-instruction regression controls produce satisfiable counterexamples. [Public fixture](public_order.c)

Replay with Python 3.12, Triton library 1.0.0rc4, the project’s native Python dependencies, ARM64-capable clang, LLD and qemu-aarch64. Supply a writable temporary directory large enough to map the client ELF.

```sh
python3 -B proof/client-p384-order/check.py /path/to/nitro-client \
    --clang /path/to/clang --lld /path/to/ld.lld --qemu /path/to/qemu-aarch64 \
    > /tmp/client-p384-order.json
cmp /tmp/client-p384-order.json proof/client-p384-order/evidence.json
```
