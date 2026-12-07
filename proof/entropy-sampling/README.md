# Distribution of completed 32-byte NSM fills

The service’s Noise implementation fills a 32-byte private seed from its resolver and clamps the seed when deriving the public key. A successful NSM `GetRandom` can return more bytes than a fill needs. The verified fill consumes the necessary prefix and wipes the whole returned chunk. Its next invocation starts after the entire previous reply. [Service RNG and clamp](../../tee/src/noise.rs) · [NSM adapter](../../tee/nitro/src/nsm.rs) · [Executable fill](../../tee/boundary/src/entropy.rs)

`observed_fill` calls that executable fill. `next_fill` then proves the relation for a new invocation starting after any previously certified history. Failure poisons the resolver and leaves every output byte zero. Consider a fixed public sequence of `q` successful fills and let `U` be its total number of discarded final-reply bytes. The log contains `32q + U` bytes. [Fill and finite fiber proofs](../../tee/boundary/src/entropy_sampling.rs)

| Specified output from the `q` fills | Exact number of raw device tapes yielding the output |
| --- | --- |
| Any tuple of 32-byte raw seeds | `256^U` |
| Any tuple of valid clamped seeds | `256^U × 32^q` |

For raw outputs, the forward and reverse theorems enumerate the entire fiber by ranking the discarded bytes. For clamped outputs, a second index ranks the five suppressed raw bits in every seed. The proof uses the executable clamp’s existing inverse and shows that all coordinates reconstruct the original complete hardware tape. The denominator theorem factors `256^(32q+U)` into the common fiber size and `(2^251)^q`. [Clamped fiber and normalization proofs](../../tee/boundary/src/entropy_clamping.rs) · [Executable clamp and inverse](../../tee/boundary/src/noise_encoding.rs)

The corresponding probabilities require a **jointly uniform hardware byte tape conditional on the public success and overshoot schedule**, including prior information given to the observer. Under that premise, raw outputs form independent uniform 256-bit strings and clamped outputs form independent uniform samples over `2^251` valid values. Marginal byte quality alone does not supply this condition. Content-dependent failures or lengths can select a biased subset. Hardware entropy quality, device fidelity, deployment linkage, the client’s separate RNG and public-key distribution after scalar multiplication continue to require their respective evidence.

## Reproduce

```sh
python3 proof/entropy-sampling/check.py
```

The checker runs the complete boundary crate in strict Verus mode and rejects seven mutations covering a reused reply byte, discarded-prefix position, surplus ranking, repeated consumption of previous calls, mask-bit reconstruction, mask indexing and the two-coordinate fiber. The receipt records proof source and log hashes under `target/entropy-sampling/receipt.json`.
