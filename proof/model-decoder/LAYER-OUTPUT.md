# Native output and feed-forward computations for all 28 decoder layers

For each BF16 layer on both recorded ARM64 service images, the checker starts at its loop header, executes the linked QKV and head code to the first K/V copy, and checks the resulting output-matrix descriptor. With the legal incoming hidden vector and cache prefix, the layer computes its attention output, both residuals and the succeeding hidden vector. Layers 0–26 return to the loop header at `0xb3ded4` with the incremented layer index. Layer 27 reaches terminal normalization dispatch at `0xb3f28c` with X17 equal to 28. [Layer entry](layer_entry.py) · [Executable checker](check_layer_output.py) · [Results for both binaries](layer-output-evidence.json)

Let `base = model + 311164928 + layer * 31461888`. The 1,024-row, 2,048-column output projection uses the BF16 matrix at `base + 8390656`. It consumes the current layer's complete attention output. The residual adds the projected value to the incoming hidden word at each of the 1,024 positions. The next RMSNorm uses 1,024 BF16 scale words at `base + 12585472`. The linked gate, up and down projections then consume this layer's matrix descriptors. Between them the 3,072-word SiLU uses the native exponential and binary32 operations. The second residual adds the down projection to the hidden words produced by the first residual. [Attention](SOFTMAX.md) · [Output projection](OUTPUT-PROJECTION.md) · [Numerical FFN proof and offsets](FFN.md)

The proof carries the original rotary index in X21, query pointer in X25, frame pointer in X29, stack pointer and 32 eight-byte stack fields across K/V append, cache publication, attention, the four matrix multiplications, RMSNorm, SiLU and the residuals. Instructions restore the remaining loop-header registers at each outgoing edge. An arbitrary-byte frame check separates every live spill, the model bytes, logits and retained decoder metadata from the writable ranges. The layer-27 position increment receives its own store and frame checks. Nine instruction substitutions give solver counterexamples, including corrupting a saved output pointer, the return-frame register, or the position counter address. [Carry and memory geometry](layer_output.py) · [Caller transitions](ffn_caller.py)

The result uses the selected BF16 model layout, valid token and position, initialized cache history, mapped and separated stack/object/cache/logits allocations, immutable model and program, and the established binary32 execution environment. Its endpoint is the terminal normalization dispatch. The native tail from dispatch through the API result has a separate proof. [Terminal logits and decoder return](TERMINAL-LOGITS.md) · [FP environment](../machine/fp-controls/README.md)

Four independent whole-model executions on QEMU use the approved checkpoint, tokens 17 and 151935 at position zero, and CPUs `max` and `cortex-a53`. At each layer the fixture captures the real attention vector and hidden input, independently recomputes the four projections, both residuals, normalized and activated words, and compares the machine outputs. Each call checks the live frame at eight cuts per layer. The finite comparison covers 1,605,632 output words and 896 live-frame observations. [QEMU fixture](layer_output_vectors.py)

```sh
source scripts/env.sh
python3 -m pip install cvc5==1.4.2 numpy
python3 proof/model-decoder/check_layer_output.py /path/to/nitro-service --controls
OPENBLAS_NUM_THREADS=1 python3 proof/model-decoder/layer_output_vectors.py \
  /path/to/nitro-service /path/to/weights.bf16 --clang clang --lld ld.lld --qemu qemu-aarch64
```
