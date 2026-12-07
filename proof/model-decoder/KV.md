# The layer-zero K/V record at native attention entry

On both selected service images, the real call to `decoder_attention::run` at `0xb3f040` enters `0xb3ade0` with the complete layer-zero K/V record available. For any active, valid layer-zero cache with `0 <= position < capacity <= 2048`, the following relationship holds for the incoming word count `used = 57,344 * position`. [Source append contract](../../src/decoder_cache.rs) · [Cache invariants](../../src/layered_cache.rs) · [Verification receipts](kv-evidence.json)

| Cache word after the call setup | Value |
| --- | --- |
| `used + i`, for `0 <= i < 1024` | Exact 32-bit pattern of rotated key lane `i` at `Decoder + 16488 + 4*i` |
| `used + 1024 + i`, for `0 <= i < 1024` | Exact 32-bit pattern of value projection lane `i` at `Decoder + 20584 + 4*i` |
| Every cache word outside this 2,048-word record | Its incoming value |

The code sets the used count to `used + 2048` and the pending layer to one. The completed-position count stays at `position`. The original query and the two decoder K/V buffers survive. The linked call passes `Decoder + 24` as the cache, layer zero, the saved position, the 2,048-word query at `Decoder + 8296`, the 2,048-word scores buffer at `Decoder + 61544`, and the 2,048-word attention output at `Decoder + 24680`. The ninth argument, the length of the output buffer, occupies the caller’s first stack slot. The native link is `0xb3f044`. [Head output used by this proof](HEADS.md) · [Native append and call transitions](kv_cuts.py)

## Staging, guards and stores

The calls at `0xb3ef50` and `0xb3ef64` each copy 4,096 bytes using the actual linked musl `memcpy`. Their aligned stack destinations start at `SP + 272` and `SP + 4368`. An exact 649-instruction replay labels every source byte, checks all destination bytes against their source indices, checks reads and stores stay within their respective buffers, and verifies the return and live register frame. This requires ordinary readable normal memory, separated source and destination mappings, and the caller's 16-byte stack alignment. [Linked copy proof](kv_copy.py)

The machine checks whether the cache position equals capacity, the requested layer differs from the pending layer, the record width differs from 2,048, the active byte is zero, or fewer than 2,048 words are available. The first failing guard branches to the reset path at `0xb3f2c0` with the cache as it stood after staging. The remaining-space check is a 64-bit subtraction. The source cache invariant supplies `used <= storage_length`. The proof stops at the reset entry on these paths. [Bounds and failure obligations](check_kv.py)

On success the loop loads a raw 32-bit word from the packed stack record, stores it at `cache + 4*used`, then increments the in-memory used count. Under the source shape, none of the 2,048 iterations takes the exhausted or out-of-bounds edge. An arbitrary byte outside the current store and count survives the iteration. The induction checks progress, the exact final count, preservation of earlier entries and the unused suffix, and separation of cache stores from the decoder and stack. It models exclusive request-local access. The observed machine publishes the count one word at a time. The full 8,192-byte stack record remains in memory at attention entry. The source's logical clearing of its temporary therefore provides no physical stack-erasure guarantee at this cutpoint.

The counter and bounds claims use Z3 and the repository’s A64 transition model. The floating-point meaning of the incoming K/V words uses the earlier native model proofs and their FPCR and immutable-weight premises. This copying interval itself operates on raw words. The incoming cache layout and exclusivity, ordinary mapped nonwrapping memory, intact linked code, and any earlier cache history are explicit inputs. For later positions this theorem accepts any history satisfying the cache invariant. The native score and weighted-value loops are checked in the attention proof. The general softmax numerical value, later layers and final logits remain open. [Attention scores and weighted values](ATTENTION.md) [Layer-zero source model](../../src/decoder.rs)

## Independent executions

For tokens 0, 17 and 151,935 at positions 0, 1 and 2,047 respectively, a binary32 reference computes K, V and Q from the approved packed checkpoint. The QEMU fixture checks both stack copies, the resulting cache record, neighboring words, the full query, cache metadata, and the native attention arguments on two service ELFs and two CPU profiles. Position zero uses the native constructor. The two other positions seed valid public metadata and a sparsely mapped backing store at the decoder entry, which avoids replaying unrelated earlier tokens. Ten additional executions change one cache guard after staging and observe rejection before cache writes. [Fixture and comparator](kv_vectors.py)

```sh
source scripts/env.sh
python3 -m pip install cvc5==1.4.2 numpy
python3 proof/model-decoder/check_kv.py /path/to/nitro-service --controls
OPENBLAS_NUM_THREADS=1 python3 proof/model-decoder/kv_vectors.py \
  /path/to/nitro-service /path/to/weights.bf16 \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```

The last layer reuses 24 bytes of its temporary for weight descriptors. The remaining 8,168 bytes survive the normal decoder return and an immediate reset with disjoint spill and owner storage. [Compiled lifetime and cleanup scope](KV-LIFETIME.md)
