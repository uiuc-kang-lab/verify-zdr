# Failure after any reached accumulator addition

At the selected ARM64 wNAF accumulator call, a zero C return from point addition reaches the ECDSA callback's signed return of −1. This applies after any finite digit-loop history that reaches the addition with the ordinary two-row table and the recorded live-storage and helper contracts. The selected field or point values can change during that history. A failed output can contain partially updated coordinates.

The checker traverses both edges of every conditional caller branch in the digit loop. Triton checks each reached instruction preserves SP, X29 and the three ownership registers X23, X25 and X26, and checks that the caller issues no stores. It verifies the five direct calls against linked symbols. The helper contracts retain the caller's live arrays, allocation ownership and saved frames while allowing updates to the designated point. By induction, the loop preserves that ownership frame across any number of column and row transitions. The only incoming path to the addition passes a test on W19; the solver verifies that its taken edge requires W19 to be zero.

For each of the sixteen window-width combinations, the check executes the original successful setup and batch-normalization call boundary with the recorded representative allocation addresses. It proves that the digit loop preserves the group register, then checks that the actual call passes that group, the output as both destination and left operand, and the original context. At the failed addition return it gives all other general-purpose registers arbitrary values, subject only to the tested W19 and the zero result in W0. The original cleanup reloads the registers it needs, frees the live points, arrays and context exactly once and bypasses both affine extraction and scalar comparison. The parent verifier proof establishes the outer rejection or allocation-error outcome. Numerical success of the preceding point operations is unnecessary for this conditional error result. Valid storage, the selected allocation representation and ABI-framed helper and destructor effects remain premises. [Original failure returns](../client-p384-point-add-errors/README.md) · [Two-row caller](../client-p384-point-mul/README.md)

Run the checker with the pinned client, Triton and Capstone. Three instruction changes must fail the loop obligations.

```sh
python3 -B proof/client-p384-accumulator-errors/check.py /path/to/client --check
```
