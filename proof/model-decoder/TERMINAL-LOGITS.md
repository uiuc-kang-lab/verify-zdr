# Native final normalization and public logits

At the normal exit from layer 28, the two recorded ARM64 service images compute all 151,936 public logit words from the final 1,024-word hidden activation. The compiled code uses the last 2,048 bytes of the checked BF16 model for RMSNorm and the original vocabulary embedding table for the output matrix. It canonicalizes every NaN to `0x7fc00000`, preserves every other raw binary32 word, and returns success from `Decoder::step`. This proof starts at `0xb3f28c`. Its input includes the final hidden state produced by the preceding layers. [Source decoder](../../src/decoder.rs) · [Output specification](../../src/output.rs)

The caller proof takes the complete BF16 weight descriptor, decoder pointer in X19, offset 4,200 in X27, and the surviving original caller saves as inputs. It checks the normal branch and the complete ABI of both calls, including the destination of the original logits argument. It joins the real normalization, integer square root, packed matrix and return instructions on the same ELF. Each vocabulary row uses 128 groups of eight hidden words, with separate binary32 products and additions and the source's specified reduction order. The memory assumptions require ordinary separated mappings for the model, decoder, cache, caller stack and logits, plus unmodified code. Arithmetic uses round-to-nearest-even, masked exceptions and gradual underflow. [Native call proof](logit_calls.py) · [Normalization](RMSNORM.md) · [Matrix kernel](MATVEC.md) · [ARM worker controls](../machine/fp-controls/README.md)

The output loop processes 18,992 groups of eight. The checker follows the original branches for all 256 combinations of NaN and non-NaN lanes in a group. Each lane retains an arbitrary 32-bit input within its class. Z3 checks both classes are inhabited and proves that the unsigned comparison after sign removal selects exactly the NaN encodings. The byte-footprint and rank obligations cover the whole 607,744-byte output. Replaying the entry spills and epilogue restores SP and X19–X30 and reaches the original return with W0 equal to 255. [Class and return proof](logit_return.py) · [Memory and loop bounds](logit_geometry.smt2)

The checkpoint fixture enters the real constructor and decoder step, observes the hidden activation after all 28 layers, and independently computes the complete terminal normalization and vocabulary matrix. A second fixture runs the original compiled output loop with mixed signed zeros, subnormals, infinities, signaling NaNs and quiet NaNs across every eight-lane class combination. Neither fixture changes guest code. [Checkpoint replay](logit_vectors.py) · [Raw-word fixture](logit_class_vectors.py) · [Verification records](terminal-logit-evidence.json)

```sh
source scripts/env.sh
python3 proof/model-decoder/check_terminal_logits.py /path/to/nitro-service --controls
python3 proof/model-decoder/logit_class_vectors.py /path/to/nitro-service --clang clang --lld ld.lld --qemu qemu-aarch64
python3 proof/model-decoder/logit_vectors.py /path/to/nitro-service /path/to/weights.bf16 --clang clang --lld ld.lld --qemu qemu-aarch64
```
