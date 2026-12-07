# Immutable Qwen3 rotary-position constants

This host-only tool replaces runtime `powf`, `sinf`, and `cosf` calls with public
immutable model constants. It uses pinned `libm` 0.2.15 and exactly the original
decoder's f32 expression order, without fused operations or fast-math flags.
The 2048 positions and 64 channels produce 262,144 f32 bit patterns (1 MiB),
ordered `[position][channel][sin, cos]`.

From the repository root:

```sh
bash -c 'source scripts/env.sh; cargo run --offline --locked --release --manifest-path experiments/rope-generator/Cargo.toml -- --check src/rope_data.rs'
```

Use `--write` instead of `--check` only when intentionally regenerating the
checked-in file. Generation does not read weights, request data, or secrets.
The tool and `libm` are build-time dependencies only. A successful `--check`
establishes reproducibility on the executing target; it is not a mathematical
accuracy proof or a claim that arbitrary libm/compiler/target combinations
produce identical bits. The checked-in bit patterns fix the inference artifact
independently of the deployment host. Bounds and immutable access belong to the
runtime proof; numerical parity remains a reference-test obligation.

The generated constant is opaque to automatic Verus unfolding, so kernel proofs
reason about fixed table entries without expanding all 262,144 literals into
every solver query. Its initializer is still checked; this is not an external
body, trusted axiom, or change to the runtime data. `rope::pair` borrows the
table to avoid a large temporary copy in unoptimized builds.
