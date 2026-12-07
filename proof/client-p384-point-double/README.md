# Generic point doubling in the pinned P-384 client

The selected `EC_POINT_dbl` at `0x3c7834` reads slot 168 of the original Montgomery method table at `0x590760` and dispatches to `ossl_ec_GFp_simple_dbl` at `0x3d3d50`. This article checks what the selected implementation computes, including doubling the wNAF accumulator in place and writing a table double to a separate point. The ELF SHA-256 is `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`. [Two-scalar caller](../client-p384-point-mul/README.md)

## Result

Write X, Y and Z for the field coordinates decoded from the input Montgomery representation. If the input is infinity, the actual implementation clears the output Z BIGNUM top and sign and clears its Z-is-one flag. This represents infinity for any remaining X and Y. For finite input the linked arithmetic has two paths.

| Selected path | Slope numerator M | Number of numeric helper calls |
| --- | --- | --- |
| Z-is-one flag set, so Z = 1 | `3X² − 3` using the group’s stored coefficient a | 17 |
| Z-is-one flag clear, group flag a-is-minus-three set | `3(X + Z²)(X − Z²)` | 19 |

Both paths compute `V = 4XY²`, then `X′ = M² − 2V`, `Y′ = M(V − X′) − 8Y⁴`, and `Z′ = 2YZ`. They clear the output Z-is-one flag. If finite coordinates have Y = 0, this yields Z′ = 0 and represents infinity. This algebraic branch is checked without needing an order-two public point on secp384r1. [Instruction replay](native.py)

The checker executes the original public wrapper, infinity predicate, selected doubler, Montgomery multiply and square wrappers, and the ordinary return to the caller. At every arithmetic call, it records the concrete source and destination BIGNUMs and the associated field operation. It checks the field modulus or Montgomery context supplied to each routine. Its generated straight-line programs contain temporaries in the order the real machine wrote them. Separate output and exact in-place output produce the same programs even though later input loads may address the output object. The unit and nonunit paths execute 242 and 276 native instructions respectively; the infinity path executes 77 under the modeled call boundaries.

HOL Light converts the two extracted programs into field expressions and proves that each equals the linked doubling formula. It reconstructs the upstream `WEIERSTRASS_OF_JACOBIAN_DOUBLE_UNEXCEPTIONAL` proof and the P-384 primality certificate. Its selected theorem then identifies the result with affine Weierstrass addition of the input point to itself over `integer_mod_ring p_384`, with coefficient −3 and the linked SEC 2 value of b. Four hand-written theorems and two generated machine-expression theorems have empty hypotheses and no free variables. The replay checks the standard kernel axiom set. [Curve article](double.ml) · [Generation and kernel replay](algebra.py)

## What remains conditional

- Each input point and numeric destination is a valid live ordinary OpenSSL object. Inputs and scratch are disjoint except for the exact destination-equals-input layout and the operand aliases at individual helper calls. The group, point and methods are compatible. The group has the selected field, the ordinary Montgomery context, its encoded a = −3, and a set a-is-minus-three flag. A set Z-is-one hint on finite input implies its decoded Z equals one. With a clear hint, Z may equal one.
- The numerical operations must write canonical Montgomery residues. `BN_mod_mul_montgomery` receives the field Montgomery context and must return the product with one inverse radix; the square wrapper passes the same input in both multiplicand positions. `BN_mod_add_quick`, `BN_mod_sub_quick`, `BN_mod_lshift1_quick` and `BN_mod_lshift_quick` must implement the named modular operations on nonnegative canonical operands, including the actual in-place aliases. The unit-Z path requires `BN_copy` on its Y scratch copy. Capacities, allocator, context and ABI frames are explicit call premises. No universal six-limb physical top is assumed. Short or zero coordinates require the corresponding lower implementation paths.
- The success theorem assumes successful helper returns. Separately, 76 replayed failure paths cover each numeric failure site and scratch exhaustion in both finite branches and both output layouts. They reach the native zero return with balanced context cleanup and restored callee-saved registers. Output coordinates may already have been written on an error return.

The ordinary QEMU fixture constructs the selected group and attaches it to a key. It checks the actual minus-three flag, exercises G, 7G, a negative generator multiple, four projective scales and infinity, and doubles into each output layout. For every finite result it compares **all three decoded projective coordinates** to the expected formula and both affine coordinates to an independent host P-384 calculation. It checks on-curve status, the input unit hint, the cleared output hint and infinity rejection by the affine getter. Both CPU profiles pass all 12 cases. Five in-memory instruction substitutions independently falsify the native arithmetic checks. The original ELF load segments execute unchanged. [Public fixture](public.c) · [Expected results](public_vectors.py)

## Replay

Use the pinned ELF, Python with Triton, SymPy and cryptography, AArch64-capable clang and LLD, QEMU user mode and HOL Light revision `096417cac706ff0818f739bbc19f2ed499e43283`. Activate the OCaml environment for the native HOL module and use a writable, executable `TMPDIR`. The checker verifies the 2,201-file HOL Light source inventory and checks the numerical field parameters against the original client record.

```sh
ulimit -s unlimited
python3 -B proof/client-p384-point-double/check.py /path/to/nitro-client \
    --hol /path/to/hol-light --clang /path/to/clang \
    --lld /path/to/ld.lld --qemu /path/to/qemu-aarch64 \
    > /tmp/p384-point-double.json
cmp /tmp/p384-point-double.json proof/client-p384-point-double/evidence.json
```

The default cold entry loads the upstream `EC/misc.ml` ring and field infrastructure. The accelerated entry accepts an existing forkable HOL checkpoint containing this infrastructure in its `Base` and `Guarded00` through `Guarded19` modules. Supply `--hol-fifo`, each necessary OCaml `--hol-include` directory and a `--hol-shared` scratch directory visible to both processes. Each fork reconstructs the original curve theorem and prime certificate and checks the local and generated theorems. Both entries require the final success marker after the theorem and axiom checks.
