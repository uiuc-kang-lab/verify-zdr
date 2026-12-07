# The ECDSA verifier's four native scratch numbers

On the selected ARM64 client, the successful ECDSA callback obtains four distinct, zero-valued BIGNUMs from one new scratch block. They are the two modular-product outputs, the digest integer, and the affine-coordinate scratch used by the existing verifier proof. The native code requests 72 bytes for its context, 128 bytes for its first frame-index array, and 400 bytes for its first pool block. These are requested payload sizes. [Checked execution and receipt](evidence.json) · [Numerical verifier](../client-p384/equation.py) · [Digest import](../client-p384-import/README.md)

The symbolic execution starts at the callback's key-library-context load at `0x3cb998`. It runs the linked `BN_CTX_new_ex`, `BN_CTX_start`, all four `BN_CTX_get` calls, and the reached descriptor initialization and flag/zero routines. At `0x3cb9e0`, X22, X26, X24 and the spill at SP+8 hold block+0, +24, +48 and +72. The first frame saves a previous used count of zero. Both live counters are four, and the capacity is sixteen. Three additional paths start at the same callback instruction. Failure of context allocation reaches the callback's null-context branch. Failure of the frame or pool allocation makes all four actual gets return null and reaches the last scratch check's failure branch. [ARM64 instructions and solver checks](pool.py)

## Growing an existing pool

For two consecutive successful gets starting with zero or one spare descriptor, at most one new pool allocation is needed. A successful extension appends a 400-byte block to the old tail, or initializes the head of an empty pool. The block contains sixteen 24-byte descriptors and two links. All sixteen descriptors start with no backing, zero top, zero capacity and zero sign; the secure pool sets flag 8 on each descriptor. The proof gives the new allocation arbitrary prior contents. Every native effective address is checked, and modeled code can read only initialized memory. The proof checks that earlier blocks retain their contents except for the old tail's forward link and the expected metadata of the previously available descriptor, when borrowed.

The 20 ordinary, secure and allocation-failure cases cover an empty pool, a single block, and arbitrary longer valid chains. The full or one-spare chain has a multiple-of-sixteen capacity within the unsigned counter range for one extension. When one descriptor remains, the first get returns that exact slot and keeps its backing pointer and capacity. A failed second request latches the normal error and leaves existing block links and capacity intact. A failed first request yields null again on the second call. The old and new pointers, stack placement, flags and retained metadata are symbolic under valid storage and ordinary ABI assumptions. [Two-get proof](pool.py)

The existing [coordinate blinding proof](../client-p384-blind-growth/README.md) already covers two preallocated scratch descriptors and its six arithmetic calls. This article supplies the boundary cases in which those two requests need a new block. Applying it to that blinding route still requires its successful nonzero draw, usable frame indexes, the original object and arithmetic conditions, and successful allocator services. The unconditional availability of heap memory on a deployed client remains open.

## Checks and replay

Z3 and Bitwuzla check the symbolic path obligations. Five in-memory instruction changes give concrete mismatches. A sixth preserves the concrete representative but removes clearing of the constant-time flag on a recycled descriptor. The solver then finds a counterexample to the general result. The linked public pool fixture checked 18 boundary, release and reborrow cases on each of QEMU `cortex-a53` and `max`. The original signature entry also ran all six archived signatures per CPU. The recorded registers at all four scratch return sites and the continuation verified pointer spacing and retention in those actual approving calls. The archive is a public functional fixture. Release selection and live attestation require separate evidence. [Native fixture](public.c) · [Historical signature inputs](../client-p384/vectors.py)

Use the recorded Triton/solver libraries, Capstone, Clang, Rust LLD and AArch64 QEMU. The checker authenticates the full client executable and embeds its original load segments in the test runners. The checked allocator and diagnostic interfaces retain their documented allocation, zeroing, distinct live storage, cleanup and ABI contracts. The proof does not measure peak heap use or implement the allocator. A sparse checkout can point `--source` to a complete copy of the repository.

```sh
python3 proof/client-p384-context-pool/check.py /path/to/nitro-client \
  --clang /path/to/clang --lld /path/to/rust-lld --qemu /path/to/qemu-aarch64 \
  --check proof/client-p384-context-pool/evidence.json
```
