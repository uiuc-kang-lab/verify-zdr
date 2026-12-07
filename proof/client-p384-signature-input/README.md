# Normalized P-384 inputs and their native allocation paths

The selected ARM64 client imports each ES384 signature half into an owned OpenSSL BIGNUM and the 48-byte digest into a borrowed scratch BIGNUM. On the ordinary allocator path with an empty digest scratch, the three imports together request at most **five libc allocations and 192 payload bytes**. Each signature half requests a 24-byte descriptor. Each nonzero input then requests exactly eight bytes per significant 64-bit limb. A zero input requests no limbs. These counts cover the three direct imports, including the final request on an allocation-failure prefix. They exclude diagnostics, context construction, allocation overhead, and other cryptographic operations. [Proof and bounds](check.py) · [Receipt](evidence.json)

For every 48-byte input, the successful result has its original unsigned big-endian value, canonical top, zero sign and exactly the required capacity. The selected client ELF SHA-256 is `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`. The original import proof established the numerical conversion under fresh allocation and successful expansion contracts. This proof runs the importer and `bn_expand2` together, discharges the reached ordinary OpenSSL allocation wrappers, and checks separate success and failure continuations in the actual callers. [Original import](../client-p384-import/README.md) · [Native execution](execution.py)

| Native call | Successful continuation | Null allocation |
| --- | --- | --- |
| Signature halves from `0x38f6a4` and `0x38f6e4` via the shared Rust wrapper | `0x3910e8` receives the fresh owned descriptor with flag 1. | A failed descriptor request returns null before reading input bytes. A failed limb request calls libc free with null and then with the newly owned descriptor, and returns null at `0x3910f4`. |
| ECDSA digest at `0x3cbbf0`, order width 384 and borrowed empty scratch | The first `BN_mod_mul` at `0x3a7f88` receives that same scratch as its left input, the caller's inverse as the right input and the original output, group order and context. | A failed limb request leaves every field of the borrowed descriptor unchanged and arrives at the callback's error branch at `0x3cbcf4`. |

The checked intervals start at the actual argument moves in the shared Rust wrapper and ECDSA callback. Earlier proofs bind the two source slices and digest pointer to these callers, recover the order width, and show how a null digest-import return propagates through the rest of ECDSA. The fresh context proof identifies the initial digest slot at block+48. Applying this import theorem later in the callback requires that intervening inversion preserves that empty scratch descriptor. A successful inversion and its mathematical correctness retain their own premises. [Argument origins](../client-p384-import/README.md) · [Order width](../client-p384-order/README.md) · [Callback](../client-p384/SCALARS.md) · [Scratch construction](../client-p384-context-pool/README.md)

## Verification

Z3 and Bitwuzla check 49 leading-zero classes for both input ownership modes on success, 48 nonzero classes per mode on limb-allocation failure, and one unconstrained 48-byte case on descriptor failure. The latter exits before the first input load. For every native load or store, the checker verifies the effective address, bounds, write permission, object lifetime and byte initialization. It checks the original input byte-read order, SP, X19–X29 and the actual link register at each caller continuation. The three-input budget enumerates the Cartesian product of the checked success classes and checks the request prefix for each failure class.

The 28 allocator cases run the linked `CRYPTO_zalloc`, `CRYPTO_calloc` and musl `memset` bodies to the original return address under both values of the allocation-customization bit. Each success uses one call to libc `malloc` and initializes all requested bytes before the importer can read them. A null result executes the native diagnostic sequence and returns null. The original ordinary free route is executed to libc `free`. Both writable OpenSSL method slots must retain their linked default values. The proof assumes an ABI-conforming stack, stable, disjoint live inputs and ordinarily aligned storage, fresh nonoverlapping memory on successful malloc, and normal, framing behavior of libc allocation/free and OpenSSL diagnostics. The two SMT engines share the Triton instruction model. One unsupported Advanced SIMD byte-duplication instruction is lifted from its checked original encoding.

On each of QEMU `cortex-a53` and `max`, 98 public imports checked the real allocation sizes, musl zeroing calls, result pointer and numerical fields across every leading-zero count. The production signature verifier also accepted the six archived AWS signatures on each CPU. Traces identify the actual two adjacent scalar slices and the later digest import, and check the ordered malloc/zero sizes inside each invocation. Allocation failures were verified symbolically. All native runs used the client's original allocator. Five in-memory instruction substitutions were rejected, including one where the concrete witness still agreed and the SMT solver found a divergent execution for other bytes. [Public harness](public.c) · [Archive and allocator trace](import_replay.py)

## Replay

With the repository's pinned Triton, Capstone, ARM64-capable Clang, Rust LLD and QEMU, run from the repository root. A sparse checkout can use `--source` to locate the recorded dependencies. The receipt records the original ELF, direct parent and proof-input hashes, both CPU runs and the semantic controls. Operator release approval is a separate deployment input.

```sh
python3 -B proof/client-p384-signature-input/check.py /path/to/selected-client \
  --clang /path/to/clang --lld /path/to/rust-lld --qemu /path/to/qemu-aarch64 \
  --tmpdir /dev/shm --check proof/client-p384-signature-input/evidence.json
```
