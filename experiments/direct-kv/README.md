# Candidate for direct K/V publication

The scoped ARM64 lifetime analysis found 8,168 bytes of the decoder's final temporary K/V record still present at normal return on the two recorded images. This opt-in source candidate removes the temporary record. It reconstructs the previously qualified framed source and changes four Rust modules. The default service and both historical image receipts retain their original identities. [Measured lifetime](../../proof/model-decoder/KV-LIFETIME.md) · [Framed source identity](../static-sha256/framing-profile-evidence.json)

The new borrowed input carries either a contiguous slice of words or the decoder's existing key and value slices. After the usual layer, record-size and capacity checks pass, the publication loop converts one source float to its raw 32-bit representation and appends that word to the exclusive cache. The existing contiguous-slice methods call the same loop. The source contract preserves all 1,024 key bit patterns followed by all 1,024 value bit patterns, including unusual NaN payloads. It also preserves prior cache words, failure behavior and layer/position accounting. [Source change](direct-publication.patch)

The candidate source tree is `49183ae8a4706b31a9d7a4dba6ebda34e6beef0b`. The checker reconstructs the audited framed tree `48c1006bb8de155e193e53126e508801519764df` from revision `8fa4bc66f97e42e260d6318de1d5e1a1e2bdf611` and the existing static-SHA patch, then applies the direct-publication patch. The strict verifier discharged 83 obligations and rejected mutations that change the raw key bits or repeat the first word. It checks the actual session, cache, layered cache, native-float and decoder-cache modules together. It includes the repository's existing Rust float-bit specifications, including bit-preserving conversion, and uses the pinned Verus standard library. [Reconstruction](prepare.sh) · [Verifier and negative controls](check_source.py) · [Scoped evidence](source-evidence.json)

```sh
source scripts/env.sh
experiments/direct-kv/prepare.sh /tmp/direct-kv-candidate
python3 experiments/direct-kv/check_source.py /tmp/direct-kv-candidate --verus "$ZDR_VERUS" --controls
```

This source result establishes the cache publication contract and removes the source-level buffer. Native write-footprint and approved release identities require separate checks against the built candidate. Platform erasure, compiler-generated temporary copies elsewhere, and operator approval remain outside the source contract.

The independently rebuilt ARM64 candidate now has a scoped proof of its direct word loads, cache stores, progress and return, plus full one-token comparisons on two CPU models. The subsequent composition checks the 28-layer successful BF16 step and compares two consecutive calls against a weights-only reference. [Native qualification and ELF identities](NATIVE.md) · [Complete decoder proof](COMPLETE-STEP.md)
