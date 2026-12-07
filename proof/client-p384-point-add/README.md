# Native P-384 point addition

The selected ARM64 client reaches OpenSSL’s generic Jacobian point addition through `EC_POINT_add` and the P-384 method table at slot 160. On the successful field-helper path, finite inputs with unequal cross-scaled X coordinates yield the standard Weierstrass sum over the P-384 prime field. The result holds for the three checked destination layouts (separate, left, right) and all four combinations of the two input Z-is-one hints. A set unit hint requires the corresponding decoded Z to equal one. [Machine replay](native_add.py) · [HOL Light article](group.ml) · [Receipt](evidence.json)

For input triples `(x,y,z)` and `(u,v,w)`, let `A=xw², B=uz², C=yw³, D=vz³, H=A−B, L=C−D` in the field. The generic branch computes

```text
T  = (A+B)H²
X′ = L²−T
Y′ = [L(T−2X′)−(C+D)H³]/2
Z′ = zwH
```

The checker extracts the field-operation sequence and destination identifiers from the helper calls reached by the ARM64 instructions. It checks that all three output layouts and the even, odd and zero-numerator branches use the same decoded operation sequence for each pair of unit hints. HOL Light proves the four resulting expressions equal this formula. The kernel also proves that the signs of Y′ and Z′ relative to its stock Jacobian formula cancel under affine projection, and specializes the sum to the linked prime and curve coefficients. The final native half tests the low bit of the canonical **encoded** numerator, adds the field prime if that bit is set, and takes an integer right shift. A separate integer theorem proves the resulting representative is canonical and double its value is congruent to the original numerator. Multiplication by the Montgomery decoding factor preserves this congruence. [Generated articles](algebra.py) · [Named theorems](group.ml)

If one point is infinity, the machine copies the other point or returns its existing destination. Same-object inputs call doubling directly. For distinct finite objects with equal cross-scaled X, both equal cross-scaled Y and unequal cross-scaled Y are checked. The former calls `EC_POINT_dbl(G,out,left,ctx)` at `0x3c7834`, which dispatches through slot 168 to `0x3d3d50` with the same arguments and propagates its return. The latter clears the output Z, its sign and top, and its unit hint. HOL Light proves the corresponding affine equalities and infinity result. The separate doubling proof supplies the arithmetic for the delegated call. [Doubling article](../client-p384-point-double/README.md)

## Native premises and coverage

The machine proof uses disjoint representative addresses for the approved group, point objects, separately owned coordinate BIGNUMs, seven temporaries, the modulus and a non-null context. It instantiates those addresses in each admitted alias layout. The recorded entry and method bytes, static bindings, AArch64 instructions, metadata predicates, scratch scope, callee-saved registers, and writes are checked. Symbolic caller-saved values can be clobbered across abstract calls. The SMT solver checks satisfiability of each metadata domain and rules out a violation of the branch, ABI and memory postconditions on that domain. The caller must supply valid pointers, canonical field coordinates with synchronized BIGNUM top/limb/flag data, compatible method/curve tags and the ordinary ABI frame.

Successful lower helper calls must implement the named operations with adequate capacity and their actual destination aliases. These include Montgomery multiplication and square, modular field add, subtract and shift, exact copy, odd integer correction and right shift, and the scratch allocator. The available field-addition lane discharges its own admitted call boundary. Any remaining helper machine-code or allocation obligations apply at the actual operand widths, including short and zero coordinates. Failure exits of the numeric helpers and allocation failure are outside this successful-path receipt. [Field addition](../client-p384-field-add/README.md) · [Multiplication caller](../client-p384-point-mul/README.md)

The public fixture constructs on-curve points in fresh processes and executes the original ELF load segments on both QEMU CPU profiles. It checks both affine output coordinates against an independent public scalar-to-point calculation, curve membership and the generic projective Z. The samples include rescaled equal and opposite points and both parities of the encoded numerator. Six in-memory instruction substitutions must each trigger its named erroneous postcondition. [Fixture](public.c) · [Public expectations](public_add.py) · [Controls](check_add.py)

## Replay

Supply the selected client ELF, Triton, SymPy, cryptography, AArch64 clang and LLD, QEMU user mode and the native HOL Light module environment for revision `096417cac706ff0818f739bbc19f2ed499e43283`. The checker verifies the 2,201-file stock HOL inventory. Run from the repository root with an executable scratch directory and the OCaml toolchain on PATH.

```sh
python3 -B proof/client-p384-point-add/check_add.py /path/to/nitro-client \
  --hol /path/to/hol-light --clang /path/to/clang --lld /path/to/ld.lld \
  --qemu /path/to/qemu-aarch64 --check
```

The default starts a fresh HOL Light process and loads the stock field library. The optional `--hol-fifo`, repeated `--hol-include`, and `--hol-shared` arguments reuse a running ring-library checkpoint. Both paths compile or load the same extracted stock curve definitions and proof bodies and the same addition article. The frozen receipt was generated using the checkpoint path. The checker writes the full JSON to stdout when `--check` is omitted.
