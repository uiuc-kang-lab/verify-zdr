# Sampling the exterior V2 application trials

Choose one uniform integer rank in the interval starting at zero and ending immediately before the total roster mass `M`. Each worker row occupies a consecutive interval of exactly its product weight. Zero-weight rows occupy empty intervals. The sampler uses the selected row for both its starting-state map and every coin on that trial’s bounded tape. For every Boolean test on the complete trial, the number of accepting ranks equals the original weighted count. This proves both exterior marginal identities for experiments **constructed this way**, including correlated setup and tape values. [Rank law and application theorem](sampler.rs)

For an unsigned draw with `M + E` equally likely values, the final `E` values are failed draws. The caller may assign different failure trials to the real and ideal experiments. The attempted-trial theorem retains all draws in the denominator and charges at most `E` additional accepting counts for the difference between those failure behaviors. With certified weight `C`, cryptographic cost `H`, scale `K` and deployed-to-source discrepancy `L`, the resulting probability bound is

```text
[H/K + L + (M − C) + E] / (M + E).
```

The fixed-width executable scans an explicit weight table using unsigned little-endian byte strings. Width is caller-selected and shared by all entries and the rank. Subtraction propagates borrow through all bytes. An out-of-range rank returns no row. The code uses two width-sized scratch buffers, and never expands weight into repeated rows. The compiled cases include zero weights, failed draws, a borrow crossing 96 bytes, and a boundary above 2^768. [Executable selector](wide.rs) · [Native cases](vectors.rs)

This constructs a comparison sampler. Applying its law to a deployment still requires identifying the device and OS draws, errors, issuer state, and scheduling decisions with that experiment. An explicitly materialized weight table may also be too large for a cryptographic roster. The executable takes the rank as input. The theorem assumes its stated uniform distribution. [Full single-port application bound](../padded-simulator-port-bound/README.md)

Run `python3 -B proof/padded-trial-sampler/check.py BOUNDARY_EXPORTS ROSTER_EXPORTS` in the qualified verifier environment. [Strict verification and control results](evidence.json)
