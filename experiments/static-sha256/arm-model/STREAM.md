# Stream-wrapper instruction supplement

The linked RustCrypto ChaCha20 stream wrapper at `0xb44cd4` contains 227 AArch64 instructions. Its four-byte XOR loops load a scalar single-precision register with post-index addressing at offsets 576 and 792. They select the even bytes of a 64-bit vector at offsets 596 and 812.

`stream-tail.patch` applies after `candidate-aarch64.patch`. The checker authenticates the pinned s2n-bignum source and compares the intermediate and final files against `lock.json` and `stream-lock.json`. It also verifies the identity, address, size and code bytes of the linked symbol. The extra instruction semantics are as follows.

| Encoding | Effect |
| --- | --- |
| `UZP1 Vd.8B,Vn.8B,Vm.8B` | Result bytes 0–3 are bytes 0, 2, 4 and 6 of Vn. Result bytes 4–7 are the same four bytes of Vm. Vd bits 127–64 become zero. |
| `LDR St,[Xn\|SP],#simm9` | Load four bytes from the original base address into Vt bits 31–0, clear Vt bits 127–32 and add the signed immediate to the base. The pinned model's existing scalar load also records this memory access in its event trace. |

These operations correspond to the UZP1 (vector) and LDR (immediate, SIMD&FP) entries in the Arm instruction reference. [Arm A64 ISA](https://developer.arm.com/documentation/ddi0602/latest)

Run the independent assembler and QEMU check with Clang, LLD and AArch64 QEMU user mode on `PATH`. Explicit `--clang`, `--lld` and `--qemu` paths are accepted.

```sh
python3 experiments/static-sha256/arm-model/check_stream_instructions.py
```

Replay the kernel checks with the recorded candidate ELF and an independent directory containing the pinned HOL Light and s2n-bignum archives or their authenticated source trees. `--fetch` enables archive downloads. The receipt records the exact theorem statements and input hashes. The linked-image check requires successful decoding at every instruction boundary in the 908-byte wrapper.

```sh
python3 experiments/static-sha256/check_stream_model.py "$CANDIDATE_ELF" \
  --tools "$PROOF_TOOLS" --output target/static-stream-model
```

## Cached and partial-block transport

`check_stream_transport.py` uses the same instruction model and linked bytes. It additionally checks the wrapper's counter-capacity decision on entry with a cursor in 1–63, both ways it consumes saved keystream, and the XOR tail after generation of a partial block. The cached-prefix theorems cover every effective byte count for their two branches. Their postconditions specify the exact in-place bytes at the two control-flow joins. The trailing theorem covers lengths 1–63 from the native tail entry to the cursor-store instruction. The kernel receipt records each statement and its program counter boundaries.

```sh
python3 experiments/static-sha256/check_stream_transport.py "$CANDIDATE_ELF" \
  --tools "$PROOF_TOOLS" --output target/static-stream-transport
```

The full-image QEMU harness calls the actual wrapper and compares the complete cipher state, cache, cursor, destination, and padding against the expected result. The reference uses a separate ChaCha20 implementation from the Python `cryptography` package. The 576 inputs include every possible saved cursor and lengths around the block boundary, multi-block updates and requests that use the final available counter value. Eight additional inputs check that changing an XOR instruction in a private executable copy alters the observed result.

```sh
python3 experiments/static-sha256/check_stream_vectors.py "$CANDIDATE_ELF"
```

## Stream method returns

`check_stream_methods.py` binds the stream wrapper, its bulk helper and its scalar ChaCha20 block to the same linked image. The following results specify the output and return to the original link register. Their statements include stack layout and memory separation requirements. Requests that need fresh keystream also require room in the 32-bit block counter.

| Initial state and request | Result |
| --- | --- |
| Empty cache, 1–63 bytes | The wrapper XORs each input byte with the corresponding byte of a ChaCha20 block, advances the counter by one and stores the number of consumed bytes as the cursor. |
| Empty cache, one or more complete blocks | Each 64-byte output equals the input XOR the corresponding ChaCha20 block. The counter advances by the block count and the cursor stays zero. |
| Empty cache, complete blocks followed by 1–63 bytes | The wrapper computes every complete output block and every trailing byte. The counter includes the final partial block. The saved cursor equals the trailing byte count. |
| Empty cache, zero bytes | The wrapper returns with cursor zero and preserves the counter and core. |
| Active cache, request ending before the block boundary | The wrapper XORs the input with the corresponding saved keystream bytes, advances the cursor and preserves the counter. This includes an empty request. |
| Active cache, request ending exactly on the block boundary | The wrapper consumes the saved keystream, resets the cursor to zero and preserves the counter. |
| Active cache, request crossing the block boundary | The wrapper first XORs the saved keystream into the prefix. It then uses successive generated blocks on the remaining input and returns with the corresponding final counter and cursor. The prefix survives every later write. |

For every initial cursor, the QEMU check also feeds the native result of each call into the next. Five calls with independently checked outputs are compared with a single call on their concatenated input, for 384 additional native calls.

The fresh-cache theorem is indexed by the byte length. Its stronger state postcondition records the entire advanced ChaCha state and the final keystream block when a partially used block remains. The active-cache theorem splits the request into the cached prefix and the remaining length, each with its own input snapshot. For both entry states, a separate capacity theorem reaches the linked failure block at offset 136 before applying a fresh block when the request exceeds the remaining counter budget.

```sh
python3 experiments/static-sha256/check_stream_methods.py "$CANDIDATE_ELF" \
  --tools "$PROOF_TOOLS" --output target/static-stream-methods
```
