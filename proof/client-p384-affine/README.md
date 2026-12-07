# P-384 projective-to-affine X in the ARM64 client

After a successful point multiplication, the selected ECDSA callback passes the group, projective result, caller-owned X buffer, null Y pointer and existing `BN_CTX` to `EC_POINT_get_affine_coordinates` at `0x3cbca0`. Conversion success passes this same X buffer to `BN_nnmod` with the **group order**. Conversion failure branches to the callback’s error path at `0x3cbd9c`. The field conversion itself uses the **field prime**. The selected ELF has SHA-256 `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`. [Selected curve and method](../client-p384/README.md) · [Callback and order](../client-p384-order/README.md)

The checker executes AArch64 instructions from this callback cut through the public getter, infinity predicate and selected ordinary OpenSSL Montgomery methods. It reads their targets from the original method table. The native zero test reads the BIGNUM top. The native one test requires top one, low limb one and sign zero. The checker discharges these predicate identities for symbolic header and limb values across their control-flow partitions. On a compatible finite point, the X-only route reads the point’s X and Z pointers at offsets 16 and 32. It never reads the Y pointer. The default table contains the following targets. [Native replay](native.py) · [ELF and method bindings](check.py)

| Method table offset | Selected operation |
| --- | --- |
| 128 | Simple prime-field affine conversion |
| 184 | Projective infinity test |
| 248 | Montgomery multiply |
| 272 | Field inverse |
| 280 | Montgomery encode (its presence selects ordinary modular squaring) |
| 288 | Montgomery decode |

For a point storing $(X R \bmod p,Y R \bmod p,Z R \bmod p)$, with `R = 2^384`, the first numerical call decodes the stored Z. When Z is one, a second decode writes ordinary X. On the other finite route, the native inverse wrapper sets a temporary to two, subtracts it from the field modulus and calls `BN_mod_exp_mont` with exponent `p−2` and ordinary Z. It tests the returned inverse for zero. Next `BN_mod_sqr` computes its square in ordinary representation. The final `BN_mod_mul_montgomery` takes stored Montgomery X and this ordinary square. The single Montgomery factor cancels, producing ordinary `X·(Z⁻¹)² mod p`. All arithmetic call argument positions, destinations and status branches come from the decoded instructions. The checker follows the outer and inner `BN_CTX` scopes through cleanup.

HOL Light replays its upstream P-384 primality certificate and checks five closed theorems. For every natural X and every `0 < Z < p`, the general expression equals `X·(inverse_mod p Z)² mod p` and lies in `[0,p)`. For `X < p`, decoding stored Montgomery X in the unit-Z case yields X. The other theorems discharge Fermat inversion and Montgomery cancellation. The checker verifies the HOL source inventory before compiling the article, checks the kernel axiom set, and requires empty hypotheses and no free variables. [Kernel article](affine.ml) · [HOL replay](algebra.py)

The 17 native path checks cover unit Z, two non-unit BIGNUM layouts, infinity, method and curve-ID mismatch, missing field Montgomery state, two temporary-allocation failures, each field-operation failure and rejection of a zero inverse. The checker executes with a fixed disjoint object layout, symbolic branch fields and ABI caller-clobbers across external helpers. On accepted paths it also checks the callback’s reduction arguments. Five instruction substitutions in checker-owned memory must falsify a semantic obligation. Only the original bytes run under QEMU.

The native fixture constructs the ordinary group under NID 715, attaches it to an OpenSSL key and attaches known public generator, double-generator and negative-generator points under four projective scales. It checks that decoded Z survives attachment, compares returned X to the independently computed finite-coordinate values, and exercises a real infinity rejection with an unchanged X sentinel. On each case it reads `p` from the attached group and from the modulus BIGNUM of its field Montgomery context, and reads radix exponent 384. Both QEMU CPU profiles run all five cases against the original ELF load segments. [Public fixture](public.c) · [Independent expected values](vectors_affine.py)

## Remaining premises

The projective point supplied by successful `EC_POINT_mul` must represent its claimed mathematical group element in normalized BIGNUM coordinates for this field. On finite inputs, encoded Z must be a canonical nonzero field element. The numerical contracts remaining at native boundaries are successful `BN_from_montgomery` (canonical decode), `BN_mod_exp_mont` (canonical ordinary power), `BN_mod_sqr` (canonical square), and `BN_mod_mul_montgomery` (canonical product with one inverse radix). The checker also uses the usual successful `BN_set_word` and aliased `BN_sub` writes, context allocation and error-reporting frames, and stable borrowed point/group descriptors. Scratch allocations and the caller output must be live and suitably disjoint. Public native vectors exercise these premises on concrete inputs. A general machine proof of the low-level limb arithmetic, Montgomery setup internals, and preceding group multiplication remains open.

## Replay

Use the pinned ELF, Python with the repository’s Triton and cryptography dependencies, AArch64-capable clang and LLD, QEMU user mode, and the native-module HOL Light build at revision `096417cac706ff0818f739bbc19f2ed499e43283`. Activate the corresponding OCaml environment and use a writable, executable `TMPDIR` with space for the HOL binary and linked fixture.

```sh
ulimit -s unlimited
python3 -B proof/client-p384-affine/check.py /path/to/nitro-client \
    --hol /path/to/hol-light --clang /path/to/clang \
    --lld /path/to/ld.lld --qemu /path/to/qemu-aarch64 \
    > /tmp/p384-affine.json
cmp /tmp/p384-affine.json proof/client-p384-affine/evidence.json
```
