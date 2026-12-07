# Native addition modulo the P-384 field prime

The selected ARM64 client calls `BN_mod_add_quick` twice from its point-addition method and four times from its point-doubling method. For any nonnegative field representatives `A,D < p`, a successful call returns one and stores the normalized nonnegative value `(A+D) mod p`. Here `p = 2^384 − 2^128 − 2^96 + 2^32 − 1`. The proof covers distinct objects, either destination alias, equal inputs and in-place doubling. [Native proof](native.py) · [Selected point methods](../client-p384-point-mul/README.md)

The proof executes the linked caller and fixed-top prologue through their request for six writable limbs. Expansion failure returns zero. On success the input descriptors can have any physical top from zero through six, bounded by an ordinary nonnegative signed-32-bit capacity. Expansion preserves live input words, including when it moves aliased storage. A null empty limb pointer selects the function’s own stack slot. Non-null storage must support the actual word reads, including slot zero if an empty object supplies a non-null pointer. The selected modulus has six readable words. Scratch and modulus storage must be disjoint from the live input and output buffers except for the stated input/output aliases.

For each of the six columns, the original instructions bound the limb index by capacity, suppress values above the logical top, add two unsigned words and the incoming carry, and store the low word in stack scratch. The generic word proof quantifies over both fetched values, including equal values. Active reads use the corresponding original input limb. A masked read can contain arbitrary data. All original input reads finish before the routine writes an aliased output. An integer proof sums the six local equations to reconstruct the seventh carry bit and the exact sum below `2p`.

The linked six-word subtraction writes the difference modulo `2^384` and returns its borrow. The final loop combines that borrow with the saved carry to select either the original sum or the reduced words. It clears six scratch words, sets the destination top and sign, calls the pinned normalization routine on the same destination, and restores the caller's registers. The mask handles sums at or above `2^384`. The symbolic replay uses Z3 and Bitwuzla, with a direct encoding for one conditional-invert instruction unsupported by the pinned Triton release. [Word and final-selection proofs](native.py) · [Normalization theorem](../client-p384-products/README.md)

The replay checks five instruction substitutions, the original calls from both point methods, and an independent integer oracle. On both ARM CPU profiles the unchanged binary passes 331 public cases, including 89 sums with a seventh carry bit. Each observation includes the output width, sign and bytes. The corpus includes public points from the archived certificate and COSE signatures in ordinary and Montgomery representation. [Checker](check.py) · [Native fixture](public.c) · [Receipt](evidence.json)

Use the pinned client ELF, Triton with its two solvers, Z3, clang, LLD and QEMU from the parent articles. Set `TMPDIR` to a writable executable filesystem with room to link the original load segments.

```sh
source scripts/env.sh
python3 -B proof/client-p384-field-add/check.py /path/to/nitro-client \
  --solver "$(dirname "$ZDR_VERUS")/z3" --clang /path/to/clang \
  --lld /path/to/ld.lld --qemu /path/to/qemu-aarch64 > /tmp/field-add.json
cmp /tmp/field-add.json proof/client-p384-field-add/evidence.json
```
