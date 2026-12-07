# Per-layer normalization, Q/K/V projection, cache publication and attention

For each layer index from 0 through 27, the native decoder uses the correct BF16 block for its first RMSNorm, all query/key/value projections and all 24 head normalizations. Every head rotates at the request's position. The caller publishes the corresponding 2,048 K/V words to the request's cache, supplies the correct layer and original position to attention, and preserves the selected output-matrix descriptor for its return. The numerical attention result covers every legal history length. [Attention return](SOFTMAX.md) · [Cache copy and guards](KV.md)

The layer header takes the original persistent object/stack fields, the current hidden activation and the cache prefix at the specified layer. The checker replays the original decoder setup to identify the persistent fields. For each of the 28 layer indices it executes the real bounds checks, extracts the BF16 start and length of each slice, and checks the actual call arguments. It replays the head-normalization and rotation computation on arbitrary projected binary32 input words. All addresses are interpreted relative to a model pointer shifted by that layer's byte stride, so the earlier head proof applies at the selected physical rows. The caller also retains its output descriptor, current layer index, original frame saves and the position-dependent rotation data. [Layer entry and register checks](layer_entry.py)

Publishing layer 27 takes a distinct instruction path. It increments the completed position and resets the pending layer to zero. Earlier layers increment the pending layer and retain the completed position. Both paths pass the original position to attention, including when the final valid cache position has just been completed. The word-count invariant is `2048 * (28 * completed_positions + pending_layer)`. The checker proves the complete memory relation on both paths and that the last record at maximum capacity fits. The 8,192-byte temporary copy has a separate physical erasure obligation. [Rollover proof](layer_cache.py) · [Physical lifetime](KV-LIFETIME.md)

The result is a per-layer implication under the ordinary stable separated memory, immutable checked model, ABI and floating-point hypotheses. Closing the loop from the original embedding back to this header requires the post-attention residual and feed-forward suffix to reestablish its inputs. The checkpoint fixture independently checks the first normalization, every Q/K/V projection, rotated heads, cache records, output descriptor and eventual rollover at all 28 layers of a normally entered request. [Checkpoint fixture](layer_entry_vectors.py) · [Verification records](layer-entry-evidence.json)

```sh
source scripts/env.sh
python3 proof/model-decoder/check_layer_entry.py /path/to/nitro-service --controls
python3 proof/model-decoder/layer_entry_vectors.py /path/to/nitro-service /path/to/weights.bf16 --clang clang --lld ld.lld --qemu qemu-aarch64
```
