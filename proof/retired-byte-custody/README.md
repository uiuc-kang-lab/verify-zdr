# Retired byte values at custody transfer and through an idle period

On a grant accepted by the existing worker custody book, every byte of the 8,168-byte retired interval is zero in the modeled physical frame at the transfer cut. The recipient owns the allocation generation named by the matching event. This follows from each frame’s earlier completed clear and the events between that clear and the transfer. The caller supplies the physical effects of these events. It need not supply a second assertion that the memory is already zero at transfer. [Byte proof](custody.rs) · [Original grant](../interleaved-epoch-custody/README.md)

The memory model indexes a byte by event time, physical frame and offset. Reallocating a frame does not create a fresh mathematical store. The local contract says that a qualified full clear zeroes every byte of that frame. Classified noninterfering events must leave a watched byte unchanged or take it to zero. An unknown event, write, outside access, final reference or new allocation permits an arbitrary resulting byte on the affected frame. Unknown events apply to all frames. The original retirement predicate excludes these intervening events between its own full clear and its grant. The theorem applies the local contract along that prefix and uses the original allocation event index to identify the owner, even if a numeric lease repeats. [Retirement events](../retired-epoch-handoff/README.md) · [Kernel clear scope](../guest-worker-reused-frame-clear/README.md)

The post-transfer theorem follows the existing book’s actual abstract actions. Disjoint enrollments and transfers, as well as rejected operations, preserve the recipient and generation. An accepted enrollment or transfer on the watched frame ends this idle period, including an enrollment by the same principal. Native events that could invalidate a zero observation end it as well. Starting at the original full clear, one physical event interpretation suffices for the proof through any such stopped suffix. The book checks at grant that no other enrolled live epoch claims the frame.

For an earlier *partial* clear, the executable checker takes the recorded frame observations, a starting cut and an ending cut. It retains exactly the previously credited virtual bytes whose frame passed the intervening event check. It can discard one frame and retain the others. If two original virtual pages shared a physical frame, an invalidation reaches both. Two successive checks agree with a single check of their combined prefix. A new clear after a write or reallocation needs a new certificate. Maintaining exclusive custody around these partial observations remains a separate condition. [Exact interval checker](../retired-interval-coverage/README.md) · [Compiled boundary cases](vectors.rs)

Both release profiles select the kernel and worker identities in the parent receipts. Application to a deployment requires an exact inventory of original virtual pages, PFNs and allocation generations, faithful event order, architectural zeroing and write semantics, the custody book’s platform and translation conditions, and control of hidden aliases, privileged accesses and DMA. The events and allocations here are software contracts and public test inputs. A successor page-table publication, an actual cancellation or disposal trace, physical erasure and the disposition of other private data still require independent evidence.

## Replay

From a checkout with the repository toolchain installed, run

```sh
source scripts/env.sh
python3 -B proof/retired-byte-custody/check.py
```

The checker verifies the interval, retirement, translation and custody modules together, compiles the boundary cases, rejects four semantic mutations, and compares the new receipt with the frozen bytes. A sparse checkout can pass `--sources` with the pinned predecessor checkout. [Evidence](evidence.json)
