# Incremental public journal for the original installed V2 simulator

The original simulator computes its host-facing view from the actual
raw journal. The projection keeps each authorized signal and public
event in order. It retains every physical return's ticket, cut,
demand, and bytes or exact non-byte outcome. The public pointer
representation keeps no private reply field.
[Original record and step](../padded-raw-common-simulator/common.rs)
· [Original raw projection](../padded-raw-return-driver/driver.rs)

At every original `common::step`, the journal is retained or its exact
new row is appended. Ordinary hidden moves preserve the prefix.
Ordinary observed completions and physical receives or finishes use
their original reached rows. A stop or fault retains the applicable
prefix. `sync_step` applies this theorem to the executable cache given
the matching reached observation. The result is exactly the next
`common::record` projection. Every prior entry is preserved.

The physical descriptor constructor borrows the exact original
`demand::RawRow`, including the full returned bytes. It distinguishes
EOF, interruption, and failure. An application descriptor borrows its
public observation under the typed adapter's contract. The caller
supplies complete original retained observations and keeps their
backing storage alive for the view.
[Transition and executable cache](public_history.rs)

## Cost and callback boundary

A cache update uses at most one backing vector push and never scans
previous rows. Initializing from a retained descriptor vector moves
that vector. The selected callback borrows a slice descriptor, with
zero row or payload copies to construct the view. An indexed query
checks the bound and borrows the requested public row in constant
work. For any initial history, a run of fuel `f` appends at most `f`
new descriptors. The bound concerns additions to the existing
prefix and imposes no extra history cap.

The view supplies the whole original reached prefix and authorized
signal to the selected callback. The callback's declared original
semantics may depend on any row. The proof relates its result to the
actual host choice and the exact inputs consumed by `common::ask`.
The callback execution, initial descriptor construction, backing
vector growth and relocation, capture, and backing payload storage
need separate resource prices. The bound counts vector pushes and
borrowed views at the Rust source boundary. Deployed timing and
physical observation correspondence are separate inputs.
[Dispatch work already accounted for](../padded-v2-serial-dispatch-cost/README.md)

## Replay

Use the authenticated boundary and roster exports and pinned Verus
launcher from the original serial dispatch proof.

```sh
RUSTUP_TOOLCHAIN=1.100.0 python3.11 -B proof/padded-v2-public-history-cost/check.py \
  BOUNDARY_EXPORTS ROSTER_EXPORTS
```

The checker uses one verification worker, strict compilation, and
controls for dropped signals, dropped appends, conflated physical
returns, and lost indexed access to the first row.
[Receipt](evidence.json)
