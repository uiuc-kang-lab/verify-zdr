# Original occurrence offsets for residual draws

Each ordered original row occurrence contributes its original weight to a
half-open residual range when its class is residual. A synchronized row, a
witnessed disagreement, or a residual row of weight zero has zero range
length. The prefix accumulates all preceding contributions. Repeated row
digests retain separate original occurrence indices and offsets.

`rank_locates_unit` and `unit_locates_back` verify both directions between
ranks below the total residual weight and original positive residual
occurrences with an in-range unit offset. `no_overlapping_ranges` proves
that two distinct occurrences cannot contain the same rank. The original
offset is uniquely the rank minus the occurrence's prefix start.

`retained` models the selector's ordered starts and metadata. Its entries
are exactly the positive residual occurrences and have strictly increasing
starts. `bisect_right_matches_original` proves the unique upper-bound
partition on those starts. Selecting the entry immediately before that
partition returns the original index, row identity, and start, so
subtracting the start recovers the verified offset.

The [checker](check.py) pins and tests the [Python selector](../padded-v2-residual-draws/select_units.py),
including a mutation that switches to left bisect. The Verus proof checks
the range mapping and lookup contract. Applying the mapping requires the
externally qualified ordered original population and classifications, as
well as a valid residual rank from the draw procedure.

```bash
python3.11 -B proof/padded-v2-residual-occurrence-map/check.py
```

[Strict replay receipt](evidence.json)
