# Layer-zero attention output projection and first residual

On both recorded ARM64 service images, the successful attention return at `0xb3f044` leads through the full output projection, the residual update and the feed-forward RMS normalization to `0xb3f184`. This applies to all legal layer-zero cache positions and every binary32 pattern in the returned attention vector. [Attention input to this proof](ATTENTION.md) · [Verified Rust layer](../../src/decoder.rs) · [Recorded results](output-projection-evidence.json)

| Operation | Inputs | Result |
| --- | --- | --- |
| BF16 matrix-vector product at `0xb3f068` | The 2,048 attention words at `Decoder + 24680` and model bytes `[319555584,323749888)` | 1,024 projected words at `Decoder + 32872`, available at `0xb3f06c` |
| Residual additions at `0xb3f074` | Original hidden activation at `Decoder + 104` and the 1,024 projected words | All 1,024 hidden words updated in place at `0xb3f09c` |
| BF16 RMSNorm at `0xb3f180` | Updated hidden words and 2,048 model bytes starting at `323750400` | 1,024 normalized words at `Decoder + 4200`, returned to `0xb3f184` |

The output weight descriptor is built **before** the query and key head rotations. The checker executes those preparations from the model step entry, follows the descriptor and projected-output pointer across the cache append and native attention, and checks their actual use at the matrix call. The matrix is row-major with 256 groups of eight columns in each of 1,024 rows. The verified matvec makes a separately rounded binary32 product and addition for each channel's accumulator, then folds its eight accumulators in order. [Native projection arithmetic](MATVEC.md) · [Call and operand provenance](output_projection.py)

The residual loop loads eight projected words and the matching eight hidden words before adding them lane by lane. An arbitrary input memory supplies the lane values. The proof checks the machine's exact byte stores, both cursor updates and its branch on the remaining word count. Each of the 1,024 hidden indices is updated once and the residual result preserves the projected buffer. The updated hidden vector is used immediately by the 1,024-channel native RMSNorm. Its actual call has a BF16 descriptor, the expected weight range and separate output. The normalization proof runs its return to the new caller address. [Induction, geometry and semantic controls](check_output_projection.py) · [RMSNorm arithmetic](RMSNORM.md)

The result assumes the declared mapped and separated decoder, cache, stack and immutable approved weights, exclusive request-local access, and the established FPCR mode with platform preservation. The raw residual uses ARM binary32 addition. Source value comparisons use the source's NaN canonicalization. At position zero the input attention words have a closed raw numerical formula. For longer histories the projection consumes the true native attention words. The numerical softmax/source relationship is a separate obligation. [First-position bits](FIRST-ATTENTION-VALUE.md) · [FP environment](../machine/fp-controls/README.md)

A QEMU fixture runs checkpoint tokens 0, 17 and 151,935 at positions 0, 8 and 2,047 on two CPU models and both ELFs. It uses the earlier independent attention reference at all three positions, including the seeded cache histories. The independent output calculation reads all 2,097,152 BF16 matrix weights, performs the ordered binary32 reductions, adds the original embedding and computes the feed-forward RMSNorm. Twelve executions checked 12,288 words at each of the three outputs, as well as the call descriptors and return addresses. [Fixture and comparison](output_projection_vectors.py)

```sh
source scripts/env.sh
python3 -m pip install cvc5==1.4.2 numpy
python3 proof/model-decoder/check_output_projection.py /path/to/nitro-service --controls
OPENBLAS_NUM_THREADS=1 python3 proof/model-decoder/output_projection_vectors.py \
  /path/to/nitro-service /path/to/weights.bf16 \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
