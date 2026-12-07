# Finite certificates for sequential setup

The tool constructs an integer witness for the local transport rules in [the setup population proof](setup_population.md). Replay takes both the original populations and the certificate, checks every reached local constraint, and recomputes the two charges and the resulting single-arm allowance.

Run the four-ticket example from the repository root.

```bash
cd proof/ideal-attestation
python3 setup_population_certificate.py build setup_population_certificate_example.json > /tmp/setup-certificate.json
python3 setup_population_certificate.py verify setup_population_certificate_example.json /tmp/setup-certificate.json
python3 setup_population_certificate_tests.py
```

In this example three acquired tickets and two measured tickets have the same public ready outcome. Preserving each acquired ticket's conditionally equal share requires a threefold refinement. Of the twelve refined tickets, three first differ on the public outcome and four differ only at a matched open handoff. Two fair suffix tapes give the smallest whole-ticket allowance of `ceil((3 + 4) × 2 / 3) = 5`. In strict mode the closed disagreement adds three refined units.

## Input

| Field | Meaning |
|---|---|
| `version` | Integer `1`. |
| `limit` | Nonnegative common acquisition attempt limit. The first mark has index zero. The proof examines at most `limit + 1` marks, including the public end decision. |
| `strict` | Boolean. Strict mode compares the full retained endpoint on closed and open handoffs. Application mode compares the full retained endpoint on open handoffs and the public history on closed handoffs. |
| `suffix_bits` | Nonnegative number of fair suffix bits. The tape count is `2 ** suffix_bits`. |
| `left`, `right` | Arrays of acquired and measured occurrences. Both have the same original total count. Duplicate rows retain separate zero-based occurrence indices. Empty arrays and zero counts are supported. |

Every row has exactly these six fields.

| Field | Meaning |
|---|---|
| `weight` | Nonnegative integer occurrence count. |
| `attempts` | Array of complete canonical public attempt values in chronological order. |
| `end` | One of `"Limit"`, `"Policy"`, or `"Terminal"`. |
| `history` | The public history at the handoff, an array representing the formal `Seq<V>`. On the measured side each history event yields exactly one decoded attempt. The acquisition label may have a different length. |
| `handoff` | Boolean public gate evaluated on this history. The same history must have the same gate across both tables. |
| `residual` | Object with exactly `snapshot`, `challenger`, and `words`. Supply the complete retained scheduler snapshot, protected challenger state, and ordered remaining array of unsigned 64-bit words. |

Opaque domain values use JSON null, booleans, integers, strings, arrays or string-keyed objects. Integers, booleans and strings have distinct encodings. The strict loader rejects duplicate object keys and floating-point notation. Object field order has no effect on equality. The caller must use lossless, consistent encodings of the formal public attempts and endpoints. The example uses a toy finite domain.

The acquisition end reason must agree with the supplied limit and attempt count. Empty and terminal acquisitions must close the gate. The measured population may continue past the acquisition limit. Across all its rows, the same preceding public history and current event must decode to the same attempt, and the same finished history must decode to the same stop reason.

These checks establish consistency of the supplied finite representation. Applying the Verus theorem also requires the real collected draws, measured-law projection and their public decoder and gate correspondence, along with its other source and signed packet premises. The tool consumes supplied finite data. It does not execute a deployment or establish the distribution of its inputs.

## Construction and optimality

At a reached pair of prefixes, the constructor puts the minimum of the two next-mark counts on each equal mark pair, then transports the remaining unequal marks. For a parent row of weight `w` in a mark group of weight `d`, an edge transporting `m` receives exactly `w × m / d` of that row. This rule preserves the entire future distribution of each side conditional on its own observed mark. The first unequal mark charges the full edge and ends that branch. An equal End mark goes immediately to the terminal matrix. At each terminal node the constructor first transports the maximum common weight of each compatible endpoint class.

This simultaneously maximizes the public mass reaching a terminal matrix and the mass reaching a compatible endpoint among all transports satisfying these conditional row constraints. At each prefix, an equal-mark edge can carry at most the smaller of the two mark masses. Its normalized child populations are fixed by the conditional row equations, so its optimal continuation benefit is a fixed nonnegative amount per unit. Every unequal edge contributes zero surviving mass. Matching all equal marks to their individual maxima is feasible, and applying the argument inductively gives the result. At the leaves the same argument is ordinary histogram overlap. The residual charge alone can decrease in a witness that sacrifices more mass to earlier public differences.

All divisions use exact fractions. The output scale is the least common multiple of the denominators this particular routing needs. Other routings can require a different scale. Large refinements and long shared paths can increase certificate size.

## Certificate and replay

The certificate contains version `1`, a SHA-256 binding to the canonical input, a positive integer `scale`, `nodes`, and a `report`. A node path is the sequence of zero-based edge indices since the root. A reached public node supplies `edges` with `left_mark`, `right_mark`, and sparse `left` and `right` lists of `[original_row_index, refined_count]`. A mark is `["attempt", value]` or `["end", reason, history, handoff]`. A terminal node supplies a sparse `matrix` of `[left_index, right_index, refined_count]`.

Store positive entries only, list at most one entry per occurrence on an edge and at most one entry per terminal matrix cell. Omit zero-mass edges and unreachable nodes. An empty population has no nodes. Replay permits alternative edge and node orders, repeated positive edges with the same marks, larger common refinements, and feasible nonmaximal transports. Reordering edges changes descendant paths. Replay recomputes both columns’ conditional fractions by integer cross multiplication, all row and column marginals, stop decisions, compatibility and first-discrepancy costs. It checks the input binding and every claimed report field.

The Python module exports `load_json(path)`, `validate(population)`, `construct(population)`, `evaluate_witness(population, scale, nodes)` and `replay(population, certificate)`. Validation raises `ValueError` for an invalid representation. The last two return the original `total_weight`, refinement `scale`, `refined_public`, `refined_residual`, `suffix_tickets`, `budget` and `locally_maximal`. The budget is the smallest integer allowance for the supplied witness. The optimality flag checks saturation of every equal-mark and compatible-endpoint class at each reached node. An unsaturated local class can still tie the best total cost if the corresponding continuation has no compatible endpoint. To assess a separately constructed witness before attaching any claimed report, call `evaluate_witness`.
