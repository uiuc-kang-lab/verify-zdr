# Private answers after the public response header

The registered source scheduler discloses a ciphertext length when it accepts the fourth response-header byte. The checked product uses that event to run the ordinary dummy responder, perform the selected registry delivery, and exchange the honest client's receipt. Its inputs include the write result chosen by the environment and the existing addressed capabilities. The public responder receives the length carried by the one-shot permit.

`scheduled_ideal_release::online::advance` takes one real scheduler write step. If the header is incomplete or the board has already issued or cancelled the permit, the caller gets back the dummy peer without any peer I/O. On issuance it calls `Peer::answer`. The erased ticket records the four accepted source bytes, their addressed owner, the permitted body length, the dummy peer's actual output and whether that operation succeeded. It carries no private model result.

`checkpoint_port::registered_checkpoint::paired_length_release::resume` joins that step to the selected registry and the ideal client. A waiting call returns the retained request and private answer capability for later use. A finished call records the original return from each participant, including errors. The proof also exposes `collect` for schedules that interleave other activity between the public and private operations.

## What follows on a completed path

- The selected client authenticates the received response, checks its record length against ciphertext length minus the 16-byte tag, and retains its response origin on that enrollment. The extended erased journal preserves this length through interleavings. When the enrolled owner qualifies under the honest relay predicate, its returned record therefore has that length.
- The join compares the accepted four public bytes and their owner with the network-order header of the selected enrollment's actual logged response ciphertext. On a match the permit's body length equals the true returned record length minus the 10-byte private-record header. Neither model's private record is an input to the header comparison.
- On two qualified, aligned returns, the model comparison proves full addressed private-record equality when the completion classes and loaded model bytes agree. Equal non-success classes suffice without comparing model bytes. A differing body length or returned view requires a different completion class or two distinct loaded models hashing to the selected digest on successful completions. Two successful calls require the same workspace shape and output capacity.
- Successful private release requires the matching owner and request length after the honest client's second flush. If the client's received suffix equals the dummy peer's emitted frame, the final receipt hashes the exact emitted ciphertext, excluding its public header. An unmatched source return retains its origin-failure classification. A one-sided private return produces different views.

## Boundary of the claim

The public writer and the selected model registry are independent source executions in the product. The selected and ideal model types share a pinned digest. The registered delivery uses its parent theorem's Noise primitive laws. The checked equality concerns matching addressed public response headers and the registered response ciphertext. Establishing that a particular deployment, network schedule and pair of executions supply those matching public headers and an honest relay is a separate obligation. The client and server I/O histories may be interleaved independently. The theorem records their exact matching condition.

The causal continuation starts after the fourth accepted byte. At earlier prefixes the product parks its dummy peer and preserves the held client capabilities. A full simulator for environments that can react to the first three header bytes still needs an independent pre-header argument. Exact origins, accepted private lengths and model comparison belong to the retrospective proof and give the public controller no advance information.

The parent receipts bind the two concurrent public-scheduler/Noise sessions and the independent selected-checkpoint comparison. The joined checker strictly verifies the combined source and its semantic negative controls. Run it with the pinned Verus toolchain from the repository root.

```sh
source scripts/env.sh
python3 proof/ideal-attestation/check_paired_length_release.py --verus "$ZDR_VERUS"
```
