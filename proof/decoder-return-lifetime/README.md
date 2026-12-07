# The retired decoder stack during final worker cleanup

On both selected ARM64 service images, **all 8,168 bytes at final decoder-reset entry still have the same values immediately before the connected close call**. On protocol success this equality starts at the actual protocol return. On protocol error it starts immediately after the eight-byte error-box allocation returns. The box is fresh and the caller writes the returned error into it. In either case reset and workspace destruction wipe their live owners while leaving the retired interval untouched. Any byte nonzero at the start is therefore still nonzero at the close instruction. [Machine evidence](evidence.json) · [Ordinary worker lifecycle](../application-lifetime-refinement/README.md)

| Ordinary protocol result | Start of the later snapshot | Reset BL | Workspace drop BL | Before connected close BL |
| --- | --- | --- | --- | --- |
| Success (zero) | `0xb0d380` | `0xb0d434` | `0xb0d440` | `0xb0d448` |
| Error (nonzero) | `0xb0d390`, after the error-box allocator | `0xb0d3fc` | `0xb0d408` | `0xb0d414` |

The earlier response-I/O theorem identifies **88 zero bytes** at receipt acceptance, rejection and ordinary write/read failure. This checker carries the entire earlier snapshot through both original Snow destructor prologues to `0xb06398`, the test of the first provider destructor pointer. Their deepest store is 80 bytes below protocol SP. There are still intervening provider callbacks, frees and, on the error arm, error construction between that test and the later snapshot. The value of an individual byte at reset entry is consequently an input to the later theorem. It gives no additional zero credit. [Earlier receipt cut](../retired-decoder-response-write/README.md) · [Caller and destructor instruction checks](boundaries.py)

## Why the allocator cannot reach the interval with its stack

Write S for SP after the protocol has restored its `0x880`-byte frame. The old interval is `[S−11016,S−2848)`. The successful and failed cleanup arms both call reset on the decoder at S + `0x10350` and drop the workspace at S + `0x102a0`. The native owner proof supplies the reset footprints for capacities 1–2048, the seven vector loops, the owned allocation tails and the last deallocator tail call. The linked bulk memset proof includes the head and tail stores of the SIMD and DC ZVA large-zero routes for these spans. [Owner byte domains](../model-decoder/KV-LIFETIME.md) · [Large memset](../model-decoder/LARGE-ZERO.md)

The new checker follows the actual seven deallocation sites through the Rust and libc trampolines. It walks all ordinary control-flow successors, tracks pre/post-indexed SP and the extent of every direct stack store, and checks whether an outgoing call retains the caller frame. For each of the 15 functions it checks X19–X30 at every ordinary exit, including restored LR at each external tail call. A second pass checks the data origins of every indirect store base and index and every call's GP arguments. The address computation must descend from a declared input, a loaded value, a PC-relative, immediate or system source, or a defined return. Current SP never escapes as an allocator data operand. The checker enumerates the actual supervisor entries for futex and munmap. [Machine traversal](machine.py) · [Operand and ABI checks](origins.py)

The sole recursive call, at `0xb87304`, resolves the containing slot of a nested mallocng group and invokes `nontrivial_free` on that parent's metadata. The native map-length guard prevents descent from a mapped group. Under the ordinary allocator layout, an unmapped child occupies its 16-byte group header plus at least one complete child slot in its containing slot. If both groups are unmapped this requires a larger physical size class for the parent. The linked read-only table has 48 strictly increasing classes. A descent can visit at most 48 unmapped classes and one mapped terminal. The workspace can retain 32 stack bytes across a free, `__libc_free` retains 48, and each recursive group consumes 32. The resulting upper bound is **1,648 bytes**, leaving **1,200 bytes of clearance** above the interval. The separate lock, wait, error-conversion and unmap paths also fit within that bound. [Containment rank](boundaries.py) · [Symbolic byte-preservation checks](check.py)

For groups produced by the selected native nested allocator using a consistent system page size, a second calculation sharpens the bound. Triton executes the original instruction bytes from `0xb87d7c` to the actual recursive slot request or its other branch on every one of 48 classes and 32 possible input counts. The one-slot adjustment and the original class table are included. The checker calculates the longest path in the resulting strict class graph. These are upper bounds for the eligible geometries, without a requirement that the maximizing chain occur in a particular worker. [Original allocation selector replay](classes.py)

| Linux page size | Geometries taking nested allocation out of 1,536 | Maximum group frames | Workspace call stack bound |
| --- | ---: | ---: | ---: |
| 4 KiB | 282 | 7 | 304 bytes |
| 16 KiB | 549 | 9 | 368 bytes |
| 64 KiB | 804 | 11 | 432 bytes |

## Memory and lifecycle conditions

The native cuts require an ordinary, exclusively executing mapped nonwrapping worker stack, the selected image and finite normally returning operations. Live heap buffers, allocator metadata, globals and TLS are separate from the retired stack. In particular, the ordinary allocator's decorations, group links, masks, size/count/index fields and offsets must describe their real allocated objects. Accesses through these fields stay within the appropriate live data objects. The kernel honors futex semantics and munmap acts on the allocator-owned mapping passed to it. Those data and OS contracts are external. The checker audits the actual stack writes in libc and the non-stack address operands. It supplies no general proof of mallocng memory safety, allocation history, concurrency, cancellation, unwinding, later close/exit, kernel destruction or physical erasure. The final error-box allocation is outside the later snapshot.

## Reproduce

Use Python 3.12, Capstone 5.0.6, `triton-library==1.0.0rc4` and Z3 4.16.0. The original ELF must hash to `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d` and the inbound-framed ELF to `d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded`. From a full checkout run

```sh
python3 -B proof/decoder-return-lifetime/check.py \
  "$ORIGINAL_SERVICE_ELF" "$FRAMED_SERVICE_ELF" --z3 "$Z3"
```

A sparse checkout can pass `--source-root /path/to/full/checkout` for the four pinned evidence files. The default command must reproduce the canonical receipt byte for byte. Eight negative controls per image challenge the native branch, stack restoration and operand rules, parent selection and recursion guards. The symbolic checks use satisfiable starting domains and include a two-valued scope control. The checker reads the immutable ELFs and never accesses a running service or its memory.
