# Authenticated client through canonical preparation

The scalar SSE2 join covers one ordinary genuine call on the same client task, starting at the authenticated session return and ending at the native preparation RET at `0xa8a824`. The first interval includes the CALL at `0xa794f1`. The second starts at its target `0xa8a1b0`. The caller resumes at `0xa794f7` after the joined interval. The two ordered run sequences and their raw instruction-address rows must concatenate to the enclosing capture and identify the same task lifetime.

| Public pre-read state | Allocator key miss | Allocator key match |
| --- | ---: | ---: |
| Warm statx cache | 12,430,522,308 | 12,430,522,341 |
| Cold statx cache | 12,430,522,309 | 12,430,522,342 |

The table counts instructions on that thread. The physical observation adds all included work on other tasks. The model supports two ways to justify the scalar preparation charge of 12,430,518,553.

- `retired_epoch::prepare::inherited` uses the existing tokenizer window and its capture-validity premise. For this route, during the preparation interval the tokenizer label must select exactly the included runs on this task.
- `retired_epoch::prepare::replayed` projects raw instruction addresses onto the selected thread. Every one of the 800 libc invocations must match the complete ordered native address sequence for that invocation. Instructions between those bodies are counted separately and must match the 12,430,470,217 non-libc instructions established by native analysis. The theorem derives the 48,336 libc instructions and the full physical subtotal. This route permits other tokenizer tasks to run concurrently. `physical` uses the existing whole-capture validity premise to relate the derived physical count to the game observer.

The native checks establish costs for the enrolled frame, resolver choices and public memory layout. The raw-address replay specifies the evidence a capture must provide. A complete hardware trace across these 12.43 billion instructions has not been supplied. Each result concerns completion of preparation. The join does not assign an arbitrary interior observation to an instruction offset.

The optional native artifact check reproduces the scalar leaf table.

```sh
python3 check_prepare_complete_count.py "$client" "$guest_bzimage" --libc-pcs "$pcs" --check-libc-table
python3 check_prepare_scalar_pcs.py "$pcs"
```
