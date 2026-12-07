# Large zero fills in the ARM64 model constructor

The linked musl `memset` at `0xb8d3b0` returns its original destination, zeros every byte of the requested buffer and writes no other byte for the two clear sizes used by the model constructor. The proof covers any zero fill with length `64m`, `m ≥ 3`, a destination address at least 64, and `destination + length < 2⁶⁴`. It assumes ordinary writable mapped memory disjoint from the executing code. Reading `DCZID_EL0` must succeed. When its low five bits are 4, the architectural `DC ZVA` operation must complete and zero its addressed 64-byte block. Other capabilities use regular SIMD stores. [Constructor contracts](README.md) · [Linked loop semantics](large_zero.py)

After validating capacity `c` in 1 through 2048, the constructor passes `4 × 57,344 × c = 64 × (3,584 × c)` bytes on the first call and `69,632 = 64 × 1,088` bytes on the second. The checker authenticates both functions in the same ELF and replays the constructor's four entry-to-return paths before checking these size identities. This replaces the library-level zeroing premise for both calls with the stated memory and hardware operations. [Combined checker](check_large_zero.py)

| Linked native path | Proof |
| --- | --- |
| Store-only loop at `0xb8d498` | The first 16 bytes are cleared directly. The loop uses paired 128-bit stores to clear contiguous 64-byte groups, then two final pairs clear the last 64 bytes. Stock ARM HOL Light checks one arbitrary loop iteration, its exact back edge, the tail stores, and return to the caller. |
| `DC ZVA` loop at `0xb8d470` | The ordinary header stores cover the leading misalignment. Each loop iteration addresses an aligned 64-byte block and advances by 64. The final 12 bytes of instructions are identical to the SIMD path’s separately proved tail and clear the last 64 bytes before returning. |

A decoder interprets all 37 reachable instructions in the large zero paths. Presburger arithmetic checks the actual guards, pointer bounds, write intervals, counter updates, termination and coverage of an arbitrary byte address. Both hardware profiles have feasible inputs. Eighteen loop obligations and the constructor-size obligation passed. Twelve modified instruction sequences each produce a solver counterexample even with the length fixed to the constructor's 69,632-byte activation clear. [ARM judgments](large_zero.ml) · [Mutation controls](check_large_zero.py)

The linked fixture checks all 64 possible destination alignments at lengths of 192, 256, 448, 768 and 1,216 bytes. For every case it fills the complete test arena with a nonzero sentinel, calls the original routine, checks the return pointer and inspects every byte inside and outside the requested interval. Guest instruction traces identify the actual path on QEMU's `max` and `cortex-a53` CPU models. Both service ELFs passed all 1,280 tests across the four image/CPU combinations. [Fixture](large_zero_fixture.c) · [Native runner](large_zero_vectors.py) · [Evidence](large-zero-evidence.json)

## Replay

```sh
source scripts/env.sh
python3 proof/model-decoder/check_large_zero.py /path/to/nitro-service --controls
python3 proof/model-decoder/large_zero_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
python3 proof/model-decoder/check_large_kernel.py /path/to/nitro-service \
  --tools /path/to/pinned-tools --sha256 "$SERVICE_ELF_SHA256"
```
