# Compact credit for optional-ticket branches

[`fixed_overlap`](pair_credit.rs) uses the original complete-ticket column marginals and maximal by-key overlap. When every occurrence of a complete reply has one fixed successor in each arm, the original pairing has exactly the smaller arm’s reply count with that reply and those two successors.

[`original_action_credit`](pair_credit.rs) compares compact submitted credits with the original surviving ticket volume at an active cut. The original tables have a common positive width and use the same stopping rule. Each credited complete reply has its exact fixed successors, a child reserve bounded by the original survivor count after that reply, and a weighted submission at most the smaller reply count times that reserve. Distinct complete reply keys contribute to disjoint sets of pairs. A pair with an absent reply contributes zero survivor credit.

The theorem consumes qualified histogram counts and child reserves. The binding from a deployment record or a compact file to these original tables and the child scopes is an input to the caller’s proof.

Run [`check.py`](check.py) with the pinned Verus toolchain. The [evidence](evidence.json) covers the original pairing graph and mutations that permit crossed successors, credit an absence, or double-credit a complete reply.
