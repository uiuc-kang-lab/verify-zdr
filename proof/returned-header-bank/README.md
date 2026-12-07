# From actual header returns to the interleaved service bank

A lane starts with the bank's existing registered `Entry::Fresh`. It takes the original header and checked writer out of that entry, opens the header article's affine `Session`, and retains the same mounted service, private receiver and sealed packet. During the header no public method accepts replacements for any of those objects. The entry retains its original owner and generation. [Returned header source](../issued-header-transfer/README.md) · [Interleaved issued application](../interleaved-issued-application/README.md)

## Source transition

| Operation | Result |
| --- | --- |
| `Lane::open` | Consumes a whole original slot. A fresh slot lends its own writer to the session. Opening an existing Held or retired slot returns the unchanged slot and recorder. Registration has to bind the service, private peer and packet as required by the bank's own contract. |
| `advance_at` | For the selected active incarnation, calls `Session::advance` exactly once. A short return appends the exact accepted bytes to that owner's journal. Interruption preserves the byte count. A completed four-byte header remains available for installation. Zero or error retires the application continuation and returns the original updated writer and recorder. |
| `install_at` | Consumes the selected session’s `checkpoint`. It places that exact `Dated`, the exact returned writer and the original service/peer/packet into the bank's original `Cursor::Held`. It returns the same recorder. No raw call, framing operation or quota argument appears in this transition. |
| `finish_at` | Calls the original private `Entry::turn(generation,Phase::Finish(stop))` on the existing entry. The existing `issued_experiment::resume` and protected roles perform all subsequent work. A stale, out-of-range, already finished or still-streaming lane cannot consume the protected continuation. |

All three addressed operations preserve each nontarget lane **as a complete value**, including its owned writer and pending header. The runtime checks the original index and generation. The registered protected owner can differ from the index. Enrollment of the original objects establishes lane identity. The wrapper creates no second header token.

## What an observer can group

`returned_journal::accepted_prefix` proves for every legal call prefix that concatenating the bytes actually accepted on its raw returns gives exactly the corresponding prefix of the original four-byte length. `checkpoint_row` instantiates the older bank's actual abstract Checkpoint transition on that `Dated`. The comparison requires the earlier abstract board to hold the matching owner’s Fresh cell at that address. In the fine-grained execution, the original entry is parked empty while the wrapper owns the active session, and an early Finish is quiet. The abstract row’s public client bytes equal this already-returned journal, its server and private outputs are empty, and its selected board cell is the genuine Held cell. The journal and the older checkpoint row are two descriptions of the same bytes. Installing the checkpoint contributes no further wire output.

This equality is per owner. Another owner can run between two returns or before installation, and a host can choose subsequent work using those earlier returns. Registering the slots on the correct connections, attributing the native raw returns and monitor events, choosing only already available public inputs, and aligning observer/cost/time boundaries remain assumptions for an application comparison. The deployment’s joint law, any fresh issuer, and a numerical probability bound remain open. The older application’s shared-law residual remains an input. Its reached-run and private-delivery premises, including reciprocal peers where required, still apply to Finish.

## Reproduction and fixture

Run the following from a complete checkout, using the pinned Verus and ordinary offline Rust toolchain.

```sh
source scripts/env.sh
python3 -B proof/returned-header-bank/check.py --root . > /tmp/returned-header-bank.json
cmp /tmp/returned-header-bank.json proof/returned-header-bank/evidence.json
```

The checker reconstructs and compares the entire staged source tables of both frozen parents from repository inputs. It verifies one crate derived from the header stage with the bank's original endpoint, dispatch, FIFO, physical and finite-round support, plus the new ownership and journal proofs. The bank's model-weighted history article remains covered by its predecessor receipt. No inference or model arithmetic is required for this movement of owned values. Semantic controls and ordinary Rust privacy tests run separately.

The in-memory fixture starts with the predecessor's two real Snow test channels and distinct private receivers. Owner 19 accepts one byte on each of two raw returns. Owner 23 interrupts its first write, then accepts three bytes. Installing B and then A leaves both journals unchanged. B finishes first. Its private return governs whether A subsequently stops or completes. The fixture checks the private records and actual per-owner framed receipt bytes. Other runs cover a zero-byte return, failure, and a fully returned four-byte header. The fixture uses public test inputs, an in-memory transport and a named non-Nitro policy.
