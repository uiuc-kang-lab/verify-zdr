# Returned prefixes before checkpoint installation

An addressed observer can read the bytes already accepted from an issued client’s request header before the scheduler installs the checkpoint. The executable journal obtains its bytes from the same retained header cursor that supplied the actual write. At a stop after two accepted bytes, a two-byte reading is known and a three-byte reading is absent. The cutoff can occur while another established session is returning a private response.

## Public observations

The read-only Header and Session accessors expose a suffix ending at the current cursor. Under the checked writer contract, a successful return means the writer accepted the reported prefix. The journal advances the original affine driver once, reads exactly those bytes, and retains their logical slot, incarnation and original Step in chronological order. Interrupt, zero and failure each retain their distinct returned outcome and contribute no bytes. A stale call appends no row. Installation leaves the wire cursor at the already returned position. The proof identifies its client increment with the addressed projection of the journal, using the physical owner retained at enrollment. A canceled finish contributes neither directional bytes nor a private reply.

The caller can use the wire-only `wire_prefix` to test widths zero through four on one named generation. It implements the original stopped observer’s `latch`. With the original 88 earlier client bytes on this same stream and the actual checkpoint offset, `original_cut` proves equality to the earlier reading of the original `at_cut` on the complete transcript. The executable `nominated` additionally requires an addressed return or a still-outstanding issue on the same registered public callback stream. The supplied slices must end at the observer’s actual nominated cut. An earlier addressed return witnesses entry into that header; it cannot date a new activation. Width zero is absent for a never-issued address or stale incarnation, and is an empty reading after observed entry. The bare byte-slice latch alone supplies no evidence that the cut occurred. Subsequent bytes leave that reading fixed. The eventual complete-transcript length test has its own inputs.

The pre-return view uses the existing `Monitor::issue` and `Monitor::returned` callbacks. A listener receives the same owner and demand at issue, or the actual Step at return, under the supplied address registration. A demand outstanding on one generation survives an unrelated return. The synchronous bank call has no intermediate Rust return while the underlying writer is waiting. The fixture checks the listener’s issue state inside the genuine call, before its result exists. A wire-only observer sees its last returned prefix there. Access to the separately disclosed Transfer channel and a correct registration are needed to observe the pending demand. The proof supplies no tool for observing hidden socket state or elapsed time.

## Private observation and workload comparison

The joint trace interleaves raw returns with the original address, signal, public increments and private deliveries of installed, stopped and completed rounds. Erasing its raw returns yields the exact earlier joint word. Projecting in the opposite direction yields the executable returned-byte journal. An honest environment can ask whether its original target received the authenticated record status at byte nine. Every intermediate header return, including a terminal header error, has an exact vote for that stopped prefix. The bank’s previous whole-word gate can still report unknown there. A failed resumed exchange with no earlier match leaves the vote unknown. The original driver freezes after a terminal header error, so this is a claim about the stopped execution prefix. An already observed matching delivery remains true through every possible extension of the actual prefix, including an unobserved failed finish.

`observed::stoppable` calls the original workload bank’s joint replay on this particular common test. It requires the environment’s prior signals and the host’s actions on their allowed coarse histories to coincide with the reached operations. Each public strategy uses only its authorized prior observations. A fine scheduler whose choices depend on an intervening raw event still needs an appropriate realization in the other arm. Timely authorization of the request length before the first write, resource and packet correspondence, complete interrupted-finish traffic, clock visibility and the calibrated joint population remain independent premises. The selected binaries keep their existing identities. The new methods operate in the verified software model.

## Replay

With the repository’s pinned Rust and Verus toolchain and populated offline Cargo cache:

```sh
python3 -B proof/returned-prefix-observer/check.py --verus "$ZDR_VERUS"
```

The checker reconstructs both parent stages, verifies the original header crate with the accepted-byte accessors, imports that fresh export into the actual returned participant, and checks semantic mutations. The ordinary Snow fixture compares every width at cuts involving two different headers, a stale incarnation, interleaved short returns, interruption, all four proper terminal offsets, cancellation, and receipt-flush failure. Both private outcomes after failure are exercised. It performs 28 checks of an outstanding issue inside the actual raw call. These are deterministic development fixtures with no external connections.

[Issued execution history](../issued-execution-history/README.md) · [Issued header transfer](../issued-header-transfer/README.md) · [Stopped private receipt and header](../stopped-private-receipt-header/README.md)
