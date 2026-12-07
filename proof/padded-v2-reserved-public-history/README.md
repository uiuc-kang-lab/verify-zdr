# Fixed-storage public history for a bounded V2 run

The original public history grows by at most one descriptor per selected
common simulator step. Holding an initialized descriptor buffer before the
run lets the executable recorder use fixed storage after enrollment.
`Reserved::from_initialized` accepts an already provisioned vector and the
original visible prefix length. It checks that the unused initialized slots
can hold one descriptor for each unit of the remaining public fuel.

`Reserved::sync_step` links each update to the original `common::step`.
A reached row overwrites the next initialized slot. A selected physical
step without a public return, or an internal turn with no new row, consumes
fuel and preserves the visible history. A stopped run does not invoke
this positive-fuel transition. The proof retains the original prefix,
the exact reached signal and public event, and
`used + remaining_fuel <= initialized_slots`.

`Reserved::view` borrows only the initialized *visible prefix*. Unused
descriptors remain hidden even if their values look like valid earlier
rows. At each selected step the recorder makes at most one indexed
replacement and one fuel update. It neither grows nor replaces the
backing vector, so the recorder performs no backing-vector allocation
or relocation after initialization. The checked `capacity` field is the
number of initialized descriptors. It is independent of the allocator's
actual reserved capacity. The allocator's work, initial descriptor
provisioning, borrowed payload lifetime, original observation capture and
caller host callbacks remain separate obligations.
[Original incremental public projection](../padded-v2-public-history-cost/README.md)

## Replay

Use the authenticated boundary and roster exports and qualified Verus
launcher and Rust toolchain from the original public history check.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-reserved-public-history/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

Set `ZDR_VERUS` and `ZDR_VERUS_TOOLS` to the selected launcher and tools
directory. The strict checker compiles with one verifier worker and
rejects out-of-storage initialization, dropping an actual descriptor and
exposing the unused suffix. [Strict receipt](evidence.json)
