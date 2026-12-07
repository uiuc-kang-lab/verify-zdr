# Native P-384 order inverse and signature scalars

For every admitted signature scalar `0 < s < n`, the ordinary successful P-384 order-inversion path in the selected ARM64 client returns the numerical inverse of `s` modulo the group order `n`. Its descriptor still has six physical words. A numerical inverse of one therefore has five zero high words. Both native modular products accept this representation, and the two scalar arguments passed to `EC_POINT_mul` are `BE48(digest) × s⁻¹ mod n` and `r × s⁻¹ mod n`. The second product overwrites the inverse descriptor after the first has finished. [Checked article](contract.ml) · [Evidence](evidence.json)

## What the kernel checks

The existing exponentiation interpreter executes the linked fixed-window routine, including its table stores, gathers and conversion adapters. A new observer tracks the producing call and limb position of each physical word through those operations. It recovers both operand producers before an in-place write, checks that all six selected words came from the same result in order, and identifies the exact producer consumed by the final decoder. All four ABI-aligned stack residues modulo 64 give the same 486 ordered pairs and final result. Node zero is the six-word constant `2^384 − n` and node one is the conversion of the original scalar. [Graph extraction](circuit.py) · [Linked inversion route](../client-p384-inverse/README.md)

HOL Light builds a predicate over this extracted graph. At each conversion or multiplication its premises are the raw six-round integer equation `R × t = x + n × q`, the native bound `t < 2n` and the value selected by the final subtraction, where `R = 2^384` and `x` is the actual operand or product. The kernel derives the canonical Montgomery value from those premises. It composes each actual pair, converts the last value to the ordinary domain and replays the group-order primality certificate and Fermat theorem. The three closed conclusions establish the inverse, its range, and both reduced scalars under the Euclidean division equations. The receipt binds the definition of the graph separately from these conclusions. [Kernel replay](kernel.py)

The underlying native equations come from the original six-word multiplication and conversion proofs. The checker re-executes the accumulation, bound and final correction arithmetic, and checks the order, inverse word and `RR` of the selected context against its original setup receipt. For each inverse significant width 1–6 and other-factor width 0–6, it replays both destination layouts with a physically six-word inverse. The input words remain symbolic. The ordinary product is normalized before division, and the separate or aliased destination is normalized again afterwards. The linked wide division covers all resulting 0–12-word products. [Physical consumer](physical.py) · [Montgomery product](../client-p384-mont-product/README.md) · [Forward conversion](../client-p384-mont-encode/README.md) · [Reverse conversion](../client-p384-mont-decode/README.md) · [Wide division](../client-p384-wide-remainder/README.md)

## Scope and replay

The result starts after admission of `r,s` to the ordinary secp384r1 signature callback, for its exact 48-byte digest and selected group context. It uses the parents' valid accessible objects, nonwrapping disjoint regions except the enumerated aliases, sufficient stack, ordinary ABI, and successful storage-preserving allocation, copy and context helpers. Native instruction lifting and SMT supply the physical row and division premises. HOL checks composition and arithmetic under those premises. Arithmetic at and after the point multiplication call, earlier signature parsing, allocation-failure behavior, runtime bounds, release approval, hardware and deployment have separate scopes.

The unmodified linked inverse and both real product entries also run on QEMU `max` and `cortex-a53` for 36 public cases per profile. The fixture records the top, sign and all 48 value bytes immediately after inversion, after the separate first product, and after the aliasing second product. These finite observations include every inverse significant width, zero digest and maximum 384-bit digest. The checker changes the last table source and three caller operands as negative controls and checks the concrete counterexample to replacing physical width with significant width. [Native fixture](public.c)

Run in the original HOL Light OCaml environment with unlimited OCaml stack, the project Python dependencies, and a fresh writable scratch directory on an executable file system. The leaf accepts the repository root through `--source` for a sparse checkout.

```sh
python -B proof/client-p384-native-contract/check.py --check \
  --elf "$TRUSTED_CLIENT" --hol "$HOLDIR" --solver "$Z3" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64" --work "$PROOF_SCRATCH"
```
