# Exact ticket reservations on branching public histories

A positive source and reference population can have many possible futures even after the same public history. If their next observed event has the same conditional distribution at every still-running common prefix, this article constructs a full-credit certificate for the existing stopped application theorem. At a full root with equal ticket totals the construction uses the original units. Attached to a smaller cohort it may require refining those units. The earlier final-byte result covered a single supported word per public seed. [Construction](reservation.rs) · [Earlier deterministic result](../final-byte-prefix-credit/README.md)

## Construction

Let the measuring tables have total masses `L` and `R` at an attachment prefix, and let `m ≤ min(L,R)` tickets be available there. At a descendant `h`, write `L_h` and `R_h` for the two original prefix masses, and `L_e` and `R_e` for the masses of the next event `e` below that prefix. The checker enumerates the distinct events from positive left rows. It includes exhaustion as a separate possibility, ignores zero-weight rows and adds repeated rows' ticket multiplicities. The required equality is

```text
L_e × R_h = R_e × L_h
```

The theorem needs this equality only before the stopping rule or an observed terminal item ends the path. A positive attachment has positive reference mass. Summing the equalities over the left support accounts for the complete right next-step mass, including exhaustion. The source and reference may follow different continuations after the stop.

Choose positive integer refinement `F` and integer `b ≤ F` with `F m = b L`. Multiply both complete measuring tables' ticket weights by `F`, retaining their original probabilities. Give descendant `h` mass `b L_h` and reserve `b L_e` on edge `e`. The checked induction proves that these reservations total the incoming amount and satisfy both conditional caps at every live node. For every stopped predicate its credited mass is exactly `b` times the original left conditional-cell vote count. When `L>0` the direct choice `F=L, b=m` always works through the entire subtree. No factor grows with the number of levels. A zero-ticket attachment receives zero credit. A common exhaustion edge consumes a certificate level and emits no terminal item. A depth one greater than the longest positive source word suffices at the root. [Prefix proof](reservation.rs) · [Root and normalization](root.rs)

For two positive raw whole populations with differing totals, `branching_root::normalize` multiplies each side by the other's total. The common denominator is their product. It proves that this change preserves the next-event rates and that the original stopped acceptance fractions agree by cross multiplication. Administrative duplication by itself supplies no cross-experiment evidence.

## Integer rounding and mismatched rates

At an unrefined live node with positive masses `A,B`, let `D=A B` and `X_e=min(m L_e B,m R_e A)`. The largest individually feasible reservation is `floor(X_e/D)`. Its lost numerator to rounding is at most `D−1` on each listed edge. The article proves that the sum of these reservations is feasible and that the total one-step shortfall, in denominator-`D` units, lies between the intrinsic mismatch `m D−sum X_e` and that mismatch plus `number_of_listed_edges × (D−1)`. This is a one-node guarantee for arbitrary conditional distributions. For unequal rates a refinement cannot erase the intrinsic discrepancy. [Integer bound](rounding.rs)

## Two measured fixture profiles

For each archived CPU profile the checker separately reconstructs the native and Snow tables, verifies the hashes of both raw columns, and uses the authentic final octet, a different octet, EOF and Hold. A shared illustrative two-stage public lottery first announces a class, then announces a directive within that class. The common host follows the directive after it appears. This extends the measured 36-event prefix with extra public observations. Their probabilities are supplied fixture parameters. The dataset supplies the continuation bytes and outcomes.

At that prefix the left weights are `1,2,1,2` and the right weights `2,4,2,4`. Six units of left mass outside the prefix make both original whole totals twelve. One incoming ticket has no feasible integer successor among the two equally likely classes. Refining by six reserves three tickets for each class, then one and two for their two children. The original one-twelfth public cohort becomes six tickets out of 72. The authentic branch gets one of those six, or one ticket out of 72 for the complete population. A second calculation uses independent rational arithmetic on all completed stopped words. With no rule stop it finds four terminal tickets and two active exhaustions. Stopping the byte class early gives three rule stops, one terminal and two active exhaustions. A separate two-event unequal-rate case pays six ninths from genuine mismatch and twelve ninths from rounding. [Fixture and independent comparison](fixtures.py)

## Application scope and replay

`branching_application::complete` calls the actual `prefix_application::application` with two constructed root certificates. Their zero residuals leave the original left header/callback bound, one common signed middle epsilon and the right header/callback bound, in the original common denominator. The theorem keeps the original fixed public seed, shared environment and host, selected stopped observer, individual application runs and sampling assumptions. It requires the local cross-products for the two actual active/reference laws and a depth covering the source words. The synthetic lottery weights do not establish a production host policy, timing distribution, cryptographic epsilon, or deployment advantage. [Application corollary](application.rs) · [Underlying stopping bound](../application-prefix-coupling/README.md)

```sh
source scripts/env.sh
python3 -B proof/branching-prefix-reservation/check.py --check
```

Use `--sources` with a full repository when the article itself lives in a sparse checkout. The checker pins both parent receipts and their inputs, reconstructs the complete verifier stage and builds the addressed prerequisites with a single verifier worker. Its new proof modules use the prior prefix article's partition lemmas by adding nested module declarations. Every original declaration and executable body stays intact. The recorded evidence includes the full verifier result and semantic controls that require actual proof errors.
