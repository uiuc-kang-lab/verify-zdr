# A public return address survives the worker’s cancellation exit

Both selected ARM64 services retain three known nonzero bytes in the retired 8,168-byte decoder stack interval at the first request for `exit_group(0)`, on the qualifying matched-receipt and pending-close path. The successful response finalizer places the same eight-byte return address there irrespective of the application's private inputs or the interval’s prior contents. This falsifies an all-zero postcondition at that instruction. The value is public executable metadata. It supplies no evidence that private model or request bytes remain recoverable. [Native proof](native.py) · [Checked results](evidence.json)

## From the linked instruction to memory

The checker reads the two little-endian AArch64 ET_EXEC files and reruns the pinned response seal and service-return proof on their actual bytes. The linked BL into the Poly1305 finalizer sets X30 to its next instruction, `0xb44c54`. The wrapper reserves 80 stack bytes and its STP stores incoming X30 as the second 64-bit word. No previous value of that slot enters this argument. The checked wrapper, leaf tag and zero writes, AEAD cleanup, strided Snow scrub, setter and worker return preserve this slot under the ordinary separate-output and caller-frame conditions. Its bytes in increasing address order are `54 4c b4 00 00 00 00 00`. [Response seal and post-return effects](../retired-decoder-boundary/README.md)

The word occupies offsets [−968, −960) from the response writer’s caller SP. The native receipt-I/O proof preserves the whole retired interval during ordinary writes, reads and receipt decisions. At the final connected close, the same eight bytes occupy [−3144, −3136) from the session SP, within [−11016, −2848). The receipt-decision and cancellation certificates determine which paths preserve these bytes through the first exit request. [Receipt I/O](../retired-decoder-response-write/README.md) · [Allocator and owner drops](../worker-lifetime-continuation/README.md) · [Connected-close cancellation](../cancelled-worker-lifetime/README.md)

| Allocator and receipt path | Public word proved at exit | Known zero bytes of 8,168, lower bound |
| --- | --- | ---: |
| Matched receipt, any qualified allocator page size | All eight | 93 |
| Existing small slots on the qualified error path, any qualified page size | All eight | 93 |
| Ordinary frame error, short receipt or mismatch, 4 KiB | All eight | 69 |
| Ordinary frame error, short receipt or mismatch, 16 KiB | All eight | 61 |
| Ordinary frame error, short receipt or mismatch, generic 64 KiB bound | Outside preserved subrange | 0 |

The five upper zero bytes are disjoint from the older zero locations. Each counted byte has a guaranteed architectural value at this cut. The generic 64 KiB error case leaves the word’s value undetermined. The selected guest page-table proof uses 4 KiB pages. Allocator results require the native allocator and noninterference premises for the indicated case.

## At the first exit and after a later handoff

The checker generates the offset used by the Verus article from the two actual instruction traces and stack-coordinate changes. At the first recorded cancellation exit for this epoch, `slot::cannot_transfer_at_first_exit` shows that every proposed transfer under the existing custody book leaves its state unchanged, including with arbitrary earlier events for other epochs. At a later qualified transfer, `slot::release_of_word_byte` specializes the custody theorem to each of these eight concrete byte positions. Its registered frame must have undergone the ordered removal, final reference, successor allocation and completed 4 KiB clear before reaching that stop. The recorded new owner and generation belong to that same physical frame. These results require faithful ordered observations, complete enrollment and inventory, architectural conditions, privilege and DMA custody, and separate disposition of other material. [Two lemmas](slot.rs) · [Custody theorem](../interleaved-epoch-custody/README.md)

The ELF result assumes the qualified response and allocator path, ordinary return and separated writes, and pending enabled cancellation at the later connected close on the sole thread with the specified TLS, locks, signal ABI, and quiescent stdio. A stalled retry can stop before reaching the exit instruction. The software requests exit status zero on both qualified close arms. Exit completion, reallocation, a platform purge and data access by a different principal require separate evidence. The selected supervisor admits at most one worker per bootstrap. Overlapping worker epochs, their enrollment, actual PFNs, physical erasure and the use of these images by a deployment were not observed. [Lifecycle proof](../machine/lifecycle/README.md)

## Reproduce

Use the Python native-proof dependencies with Capstone 5.0.6 and the Verus toolchain pinned in the custody receipt. The checker reads the immutable images as data, rechecks both native predecessor paths, verifies the joint library with one worker and `--no-cheating`, then requires the changed save, changed following store and false clear-entry conclusion to fail. The default command compares its result with the frozen receipt.

```sh
python3 -B proof/cancelled-worker-return-word/check.py \
  --original "$ORIGINAL_SERVICE_ELF" --framed "$FRAMED_SERVICE_ELF" \
  --verus "$ZDR_VERUS"
```

A sparse checkout can use `--sources` to identify the complete predecessor checkout. `--out` writes a second receipt for independent comparison.
