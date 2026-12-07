# Deterministic credit from partial campaign passes

Fix one original finite population and a true pass classifier for those
units. The independently certified good and bad sets must agree with that
classifier. Each observed pass must prove goodness for its exact original
residual unit. An original unit is identified by its roster occurrence and
copy position. Repeated row digests can still represent distinct original
units.

Every distinct passing unit reduces the worst-case bad count by one, even
in a mixed transcript containing flagged or unresolved observations. The
proof counts a repeated pass once. Flags and unresolved entries provide
no pass credit. The already certified bad population remains a lower
bound on true bad units. The upper bound is the original population
minus its certified good units and distinct residual passing units.
Comparing those counts with the charge budget gives deterministic
rejection or fit. The argument applies to every order of observation and
uses no sampling law. When every planned draw passes and its original unit
is distinct, the credit equals the draw count. In the sampling branch the
planner's zero-risk draw count is enough to certify fit by subtraction.

A separately qualified row replay can supply goodness for every original
residual unit of that row, under the same original action, tape and
classifier scope. The row map remains fixed on the original population.
The theorem subtracts any overlap with the observed passes before
counting the extra gain. An attached replay must justify the row
premise across all units it credits.

Run `python proof/padded-v2-distinct-pass-credit/check.py` with the pinned
Verus toolchain. The strict check verifies the two kinds of credit and
rejects controls for crediting all outcomes, treating repeats as distinct,
or counting a row's already credited units a second time.
