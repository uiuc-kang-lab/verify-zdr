# P-384 group-order inversion in the selected ARM64 client

On the accepted ECDSA path, the selected client calls `ossl_ec_group_do_inverse_ord` with the signature’s own scalar `s`, the group attached to its verification key, its existing scratch context and the scratch BIGNUM subsequently read by both scalar products. The group’s inverse-method slot is zero. Its fallback computes the six-limb exponent `n − 2` and invokes the fixed-top Montgomery exponentiator with base `s` and modulus `n`, the secp384r1 **group order**. For every `0 < s < n`, the successful output is the canonical modular inverse of `s`, conditional on that exponentiator’s arithmetic contract. [Linked routing](routing.py) · [HOL Light theorem](inverse.ml) · [Evidence](evidence.json)

| Code in the selected ELF | Checked result |
| --- | --- |
| `0x3c6bf0` group setup | The context placed in group slot 144 is passed to `BN_MONT_CTX_set` with the order from slot 16. Success requires successful initialization. All three modeled setup failures clear the slot and return zero. The frozen order proof checks the generator’s call here, the order installation, and the order/context copies at key attachment. [Group and key binding](../client-p384-order/README.md) |
| `0x3cbbb4` callback call and `0x3c7b3c` inverse entry | The selected RELRO table at `0x590760` has a null inverse callback at byte offset 400. The wrapper therefore takes its built-in fallback. The 33-path callback replay binds the input and destination to the subsequent verification equation. [Callback proof](../client-p384/SCALARS.md) |
| `0x3c7bb4` set and `0x3c7bc8` subtract | The linked `BN_set_word`, `BN_sub`, order comparison, `BN_usub`, and `bn_sub_words` instructions compute all six little-endian limbs in the same scratch BIGNUM, even though the subtraction destination aliases its second input. Its top is six and sign is zero. |
| `0x3c7be8` exponentiation call | The decoded arguments are the caller’s destination, original `s`, the derived exponent, the same group order, the caller’s context, and the group’s Montgomery context. For this odd modulus and valid scalar the fixed-top path retains the base, uses the supplied Montgomery context, and selects a five-bit window. |
| `0x3c7bec` through return | The wrapper converts the exponentiator’s status to a Boolean, ends its scratch frame, and restores its callee-saved registers and stack. The modeled missing-context-data, scratch, limb-growth and arithmetic failures return zero. The arithmetic postcondition applies only on success. |

The route checker executes decoded AArch64 words with tagged, disjoint objects and opaque caller-saved registers across external calls. The scalar’s magnitude is opaque to the wrapper. At the exponentiator’s base-versus-order comparison the prior normalized `BN_ucmp` theorem supplies a negative result, whose sign bit is consumed immediately. The two local capacity cases distinguish a cleared scratch with zero capacity from a scratch with at least one limb. Successful growth preserves prior limbs and supplies the requested capacity. The order comparison covers both values of the tested BIGNUM flag bit. The checker covers 22 inverse paths across those cases and eight setup paths covering fresh and preexisting Montgomery contexts. It rejects six in-memory instruction changes affecting the exponent, subtraction, base, status, selected window and Montgomery setup modulus. It executes only the original ELF in the native replay. [Machine semantics](../client-p384-import/machine.py) · [Check and controls](check.py)

HOL Light reconstructs the upstream primality certificate for the same numeric order and proves the following theorem using Fermat’s little theorem and uniqueness of the canonical inverse. The kernel checks its axiom set, empty hypotheses and absence of free variables. The native checker separately runs the selected linked routine on 42 public scalars using QEMU. These include `1`, `n−1`, intermediate limb widths and 32 deterministic SHA-384-derived scalars. Each 48-byte result equals a host extended-Euclidean inverse. [Theorem](inverse.ml) · [QEMU fixture](fixture.c) · [Replay comparison](ordinary.py)

```text
∀s. 0 < s ∧ s < n_384 ⇒
    s EXP (n_384 − 2) MOD n_384 = inverse_mod n_384 s
```

The arithmetic contract at `bn_mod_exp_mont_fixed_top` remains open. On a successful return its output must represent the canonical modular power for the supplied operands, including the Montgomery multiplication, table and final-conversion code after the window-selection cut. The physical encoding may have fixed-top padding. The theorem uses ordinary OpenSSL allocation, scratch and Montgomery setup/copy contracts, including that successful context setup binds to the supplied modulus and successful duplication preserves its contents. It assumes valid, disjoint, live descriptors and storage, a sufficient stack, normal ABI framing and the selected entry’s existing non-null `BN_CTX`. It makes no cycle-count, side-channel, deployment or whole-verifier claim.

## Replay

Use the selected ELF with SHA-256 `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`, an AArch64-capable clang and LLD, QEMU user mode, LLVM 19.1’s shared disassembler, and Python with the existing ELF-checker dependencies. Build HOL Light revision `096417cac706ff0818f739bbc19f2ed499e43283` as its normal native OCaml module and activate the matching OCaml environment. The checker compares all 2,201 HOL source digests with the frozen inventory and builds the arithmetic article afresh. Set `TMPDIR` to a writable executable filesystem large enough for the linked client runner.

```sh
ulimit -s unlimited
python3 -B proof/client-p384-inverse/check.py /path/to/nitro-client \
    --hol /path/to/hol-light --clang /path/to/clang \
    --lld /path/to/ld.lld --qemu /path/to/qemu-aarch64 \
    > /tmp/p384-inverse.json
cmp /tmp/p384-inverse.json proof/client-p384-inverse/evidence.json
```
