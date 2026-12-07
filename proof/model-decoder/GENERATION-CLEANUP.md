# Generation cleanup through the caller return

Both selected service ELFs implement two cleanup exits. Entering `0xb0de10` clears the entire output token slice. Entering `0xb0de20` preserves every output byte, including the accepted prefix. Both exits call the linked `Decoder::reset`, clear the entire logits slice if nonempty and return to the original caller through `0xb0de58`. The completion record is unchanged byte-for-byte. For a successful generation result its first eight bytes count **tokens** and its ninth byte carries the stop reason. UTF-8 byte counting belongs to the later text decoder. Error payloads also survive unchanged. [Native proof](generation_cleanup.py) · [Source generation](../../src/generation_verified.rs)

| State at entry | State at return |
| --- | --- |
| Valid decoder of capacity `c` in 1 through 2,048 | Completed position, pending layer and used word count are zero. The active flag is one. The cache's `229376*c` bytes and the 69,632 activation bytes are zero. Model, capacity and allocation descriptors retain their original values. |
| Output and logits arrays measured in four-byte words | All logits bytes are zero. The clear exit writes exactly the output slice. The keep exit preserves it. |
| Generation frame at `F = SP`, with the original prologue's save slots at `F+64..F+160` | `SP=F+160`. X19 through X29 and LR are restored, and the code returns to the saved LR. Cleanup leaves the platform register X18 and all of V8 through V15 untouched. |
| Any address outside the declared output, logits, owner and cache writes | The byte is preserved, except for 24 private reset spill bytes at `[F−32,F−8)`. This includes result padding, prompt bytes, immutable weights and the complete generation save bank. |

The cut requires X21 to point to the owner and X20 to hold the logits word count. For a nonempty logits slice, X19 is its pointer and X22 its byte length. Only the clear exit needs X24 and X26 as output pointer and byte length. The registered prologue establishes the save-bank layout. Mapped, separate, nonwrapping owned regions and aligned stack storage supply the usual ABI ownership conditions. Replaying the emission proof checks these live arguments on its six feasible terminal exits, including both cancellation observations. This handoff carries the entry's output-byte extent in X26 and assumes the caller save bank survives the earlier decoder and polling operations. Service sampling, abnormal termination and later processing in the caller have separate obligations. [Emission handoff](GENERATION-EMISSION.md) · [Source reset](../../src/decoder.rs)

## Physical stack lifetime

The arbitrary-byte proof also checks the 8,168-byte interval `[F−8280,F−112)` from the prior decoder's retired K/V staging record. Under separation from the live writable allocations, the entire interval has its cleanup-entry value at RET. This extends the scoped preservation in #118 to both generation cleanup exits. The contents at entry can depend on intervening decoder or poll calls. The runtime fixture uses a sentinel there. The earlier decoder fixtures separately observed the live record from the public model. [Compiled K/V lifetime](KV-LIFETIME.md) · [Earlier measurements](kv-lifetime-evidence.json)

## Linked zero fills

The checker covers each of the 97 lengths from zero to 96 directly. For every larger length it checks the linked SIMD route below 160 bytes and both hardware routes at or above 160. Nine obligations per route cover dispatch, first stores, loop count and updates, exact byte coverage, tail stores and termination. The loop count uses the destination's low address bits and the true length, so arbitrary output and logits sizes need no multiple-of-64 condition. For the large routes, destination addresses are at least 64, the exclusive end is below 2^64, memory is writable Normal memory, and the capability read completes where executed. When the low five capability bits are four, DC ZVA must perform the indicated aligned 64-byte zero operation. The proof checks the actual 64 reachable instructions. Its basis is the pinned instruction bytes, the documented instruction interpretation and Z3. The stock HOL iteration and tail judgments remain available for their original SIMD cutpoints. [Length proof](generation_zero.py) · [Native loop proof](large_zero.py) · [Earlier HOL results](LARGE-ZERO.md)

Forty-eight QEMU executions entered the real linked code across two service images and both CPU profiles. The checks compare a one-MiB preimage and postimage, including the cache, activation, result, output, logits, old stack and surrounding bytes. They also compare the returned SP, LR and the complete saved integer bank. Seven instruction mutations fail their respective cleanup, zero-fill or ABI claims. The prior twelve constructor controls also replay on both images. [ARM fixture](generation_cleanup_fixture.S) · [Runtime comparison](generation_cleanup_vectors.py) · [Results](generation-cleanup-evidence.json)

```sh
python3 -m pip install capstone==5.0.6
python3 proof/model-decoder/generation_cleanup.py /path/to/nitro-service --controls
python3 proof/model-decoder/check_large_zero.py /path/to/nitro-service --controls
python3 proof/model-decoder/generation_cleanup_vectors.py /path/to/nitro-service \
  --clang clang --lld ld.lld --qemu qemu-aarch64
```
