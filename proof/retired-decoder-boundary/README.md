# The retired decoder frame at bounded-chat return and response-write entry

In both selected ARM64 service images, all **8,168 bytes** previously preserved at the last successful decoder return retain the same architectural values through the normal bounded-chat return, when that was the last attempted step. On an invocation that subsequently seals an admitted response, the selected provider definitely writes **256 distinct bytes** of that interval. Of those, **88 bytes are zero** at the provider return, at the ordinary service return and at entry to the worker's response-write function. The unclassified remainder is 7,912 bytes for definite overwrite and 8,080 bytes for definite zero. The proof analyzes only immutable executable instructions and declared write ranges. [Pinned evidence](evidence.json) · [Original decoder-return result](../model-decoder/KV-LIFETIME.md)

| ELF | SHA-256 |
| --- | --- |
| Original service | `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d` |
| Inbound-framed service | `d6b843d19f7ae4f8f6916f1d28feacb4ad815dc154ac316f791209f418a0cded` |

## Final decoder return through public chat

Let C be the service's active SP at its bounded-chat BL, `0xb0e2b8`. The linked chat and generation prologues subtract 208 and 160 bytes. The decoder-return contract places its preserved part at `[C−8648,C−480)`. Both actual decoder-call continuations in generation and the generation-call continuation in chat are traversed in these shared coordinates. Each reachable stack state carries its own SP, FP and expected return SP. The two generation traversals reach 553 and 419 states. Their lowest direct store is at C−464, 16 bytes above the end. The chat traversal reaches 721 states, with its lowest direct store at C−392. The independent, rebound terminal control graph also checks the two musl syscall paths and the one indirect TLS store. The checker audits fixed stack-derived argument addresses, then uses the prior read/write contracts for operations on those arguments and on the separate owner allocations. [Root-sensitive traversal](chat.py) · [Generation cleanup](../model-decoder/GENERATION-CLEANUP.md) · [Bounded tokenizer](../model-decoder/TEXT-DECODE.md)

Cancellation polling may return normally with cancellation requested. A further attempted decoder call starts a different last-step analysis. The graph records the exact branch cutpoints leading to panic, bounds failure or nonlocal musl thread cancellation. The normal result stops before those nonreturning callees' effects. If a worker stops without completing a final successful attempted step, this article supplies no new post-chat guarantee for that invocation.

## Response-seal path

The selected service checks its buffer and response length before its call at `0xb0e364`. The binding checks the real vtable, including the setter used after seal. Snow's frame reaches C−608, detached AEAD's frame reaches C−768, and the Poly1305 finalizer wrapper reaches C−848. A control-flow dominator calculation checks mandatory instructions on the ordinary returning paths. Width, addressing register, displacement and instruction semantics determine the covered bytes. [Sealing and return checker](seal.py) · [Service dispatch and receipt sites](../native-service-record-sites/README.md)

| Credited stores inside the decoder interval | Bytes | Checked effect |
| --- | ---: | --- |
| `[C−848,C−792)` | 56 | The Poly1305 wrapper copies state to its frame. Its software finalizer then stores WZR across all 56 bytes. |
| `[C−784,C−768)` | 16 | The wrapper saves two registers. |
| `[C−768,C−712)` | 56 | The detached AEAD function stores its finalization input. |
| `[C−704,C−608)` | 96 | The detached AEAD prologue stores six register pairs. |
| `C−608+4j` for `0 ≤ j < 32` | 32 | Snow's cleanup stores WZR as individual bytes. The three intervening bytes per stride receive no zero credit. |

After the software finalizer clears its local state, the verifier checks every remaining store destination and helper on the success path. The tag store targets the separate ciphertext output. The original service's final setter stores two SIMD registers to its cipher object. Its other stores update the service result and live frame. The worker then reaches its actual write BL at `0xb05d28` on its checked length branch. That BL transfers to `0xb06554` without another stack write. The normal seal-return cutpoint `0xb0e368` and service-return cutpoint `0xb05cf8` each have the same 88-byte guarantee, independently of subsequent socket or receipt outcomes. The article stops at the write callee's entry.

A credited overwrite can store the same numerical byte as before. Some reused slots carry protected cryptographic state. For the unclassified addresses after bounded chat, the certificate establishes neither survival nor replacement. No assumption about physical erasure follows from the zero stores.

## Replay and assumptions

Use Python with Capstone 5.0.6, the repository's cryptography dependency, Z3 4.16.0, the two specified ELFs, and a full checkout. This checker runs static analyses and SMT only. On a sparse checkout, `--source-root` can point to the full checkout containing the frozen predecessors.

```sh
python3 -B proof/retired-decoder-boundary/check.py \
  "$ORIGINAL_SERVICE_ELF" "$FRAMED_SERVICE_ELF" --z3 "$Z3"
```

The replay compares the full regenerated receipt, rechecks the real service dispatch graph, checks six negated symbolic byte conditions and two satisfiable footprint examples per image, and rejects seven in-memory instruction mutations per image. These exercise an overdeep poll store, omitted frame save, skipped or duplicated cleanup stores, wrong zero source, and redirected setter. All seven predecessor receipts and the support source hashes are recorded.

The domain requires the linked BF16 success path, an aligned, nonwrapping mapped stack, separate object/output/TLS storage, stable accepted instructions and vtable, ordinary AAPCS64 returns, supported explicit zero-fill properties, and exclusive execution. The operating system must confine normal poll effects to the supplied descriptor/timeout regions. A nonreturning call, asynchronous writes, subsequent I/O, allocator internals, the physical host, and other copies require independent evidence. These results qualify the two named service images and confer no deployment authorization.
