# Conditional V2 bounds with partially supported successors

At a matched history, the continuation proof may cover only some successor
pairs with identical replies. Count a paired ticket as retained when both
complete replies are present and equal and their actual successor pair is
supported at the extended history. The comparison gives the other tickets
the whole remaining mass as an allowance. An equal return with an unsupported
successor may eventually agree, and the bound is valid even if its later
behavior differs. [Retention rule and bound](supported.rs)

Both arms keep their original conditional reply and successor tables and
sample their own votes. For any admissible adaptive policy, the first actual
difference mass remains bounded by the total mass minus the survival product.
The certificate requires a uniform lower retained count for each allowed
action at a supported paired cut and uses the original normalized table
columns. Successor coverage is required only for tickets counted toward this
lower bound. This can use partial native correspondence without asserting a
continuation theorem for every equal reply. [Policy-uniform theorem](supported.rs) ·
[Original conditional comparison](../padded-common-host-envelope/README.md)

The weighted theorem preserves the same bound over a common population of
initial state pairs and host tapes. Every positive-weight start requires the
same support certificate. Both arms keep their original vote counts and the
same denominator within that pairing. [Weighted host tapes](supported.rs)

The checked offline counter scans encoded paired rows once. It requires
complete reply codes that preserve presence and equality and certified
successor flags for the actual paired states. The refinement proves that
this count is exactly the retained ticket mass. Pending returns use their
own complete reply code. The host and simulator do not read this certificate.
[Executable counter](supported.rs)

Run from the pinned Verus environment.

```sh
python3.11 -B proof/padded-supported-reply-envelope/check.py
```

The replay checks the original marginal and stopped-tape modules and rejects
mutations that count unsupported successors or unequal replies. [Verification
receipt](evidence.json)
