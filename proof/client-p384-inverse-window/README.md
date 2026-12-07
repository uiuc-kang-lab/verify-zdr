# P-384 inversion through the native fixed-window schedule

The selected ARM64 client computes `s^(n−2) mod n` by building 32 Montgomery powers, loading one four-bit digit and processing 76 five-bit windows. Here `n` is the secp384r1 **group order**, and the signature scalar satisfies `0 < s < n`. This article discharges the preceding inverse proof’s exponentiation-schedule assumption under three narrower arithmetic contracts. It follows the original control flow through the multiplication wrapper to its six-word `bn_mul_mont` calls. [Inverse caller and Fermat theorem](../client-p384-inverse/README.md) · [Native schedule](schedule.py) · [Evidence](evidence.json)

| Stage | What the selected code establishes |
| --- | --- |
| Workspace and identity | Six modulus limbs and five window bits select 1,792 bytes of aligned, stack-backed workspace. The code computes Montgomery one as `R−n` directly from the modulus limbs, where `R=2^384`. It sends the original scalar to the base conversion. |
| Table construction | The machine stores the six limbs of each entry in the table at index `32 × limb + column`. The first two columns hold the identity and converted base. One square and 29 successive base products supply columns 2 through 31. |
| Digit extraction and lookup | The first digit is 15. The linked bit extractor reads the exponent BIGNUM at the remaining starting offsets 375 down to zero in steps of five, including windows crossing 64-bit limbs. All 77 linked gathers read every one of the 192 table words, select six limbs from the requested column, and set the destination’s physical top to six. The receipt contains every extracted digit. |
| Scan and output | Each of the 76 rounds squares its current accumulator five times, then multiplies it by the gathered power. The original final conversion receives that accumulator, the same Montgomery context and the caller’s output BIGNUM. Its success controls the function return. |

The machine checker interprets the original instruction words with six opaque limb values per arithmetic result. Only identity-preserving bit operations on those values, such as OR with zero, can pass the lookup. Arithmetic leaves introduce a label for an encoded power. Multiplication derives its label by adding the exponents of the **actually addressed operands**. The checker verifies the resulting full table, operand-by-operand trace and final exponent. The comparison with the known bits of `n−2` is an independent final check. Each of the four 16-byte-aligned stack residues modulo 64 takes 129,707 instructions across 510 distinct addresses. The checker also substitutes a false status at all 488 conversion or product wrapper returns. Each such control-flow suffix returns zero and closes its scratch frame without loading any arithmetic result. [Checked execution](schedule.py)

## Calls into the Montgomery multiplier

| Window operation | Calls | Destination alias |
| --- | ---: | --- |
| Construct column 2 | 1 | Distinct destination, two identical inputs |
| Construct columns 3 through 31 | 29 | Right input |
| Scan squarings | 380 | Both inputs |
| Multiply by the selected power | 76 | Left input |

For **all 486 products**, the native wrapper checks two top fields against the six-word modulus and passes its result buffer through the original `bn_wexpand`. The checker establishes 972 input-descriptor observations with physical top six, capacity six and sign zero. The live scratch ranges are distinct except for the listed aliases. The underlying `bn_mul_mont` receives the selected six-word limb buffers, the context’s order modulus, its `n0` pointer and count six. After a successful core return the native wrapper writes top six and sign zero. Canonical numerical range follows from the HOL theorem that every encoded power is below `n`, even when its most significant word is zero. [Machine-to-leaf arguments](schedule.py) · [Algebra](window.ml)

The arithmetic contract for the six-word core requires successful return, a stable order context, valid storage, support for the listed aliases and the canonical output `A × B × R⁻¹ mod n`. The context must contain six words for `n` and the low-word factor `n0=0x6ed46089e88fdc45`, satisfying `n × n0 ≡ −1 (mod 2^64)`. The prior article binds context initialization and copying to the selected group. The actual numerical setup of the context is an entry premise here. The separate input conversion must produce the canonical six-word, nonnegative encoding `s × R mod n` from a normalized input whose physical top can be **one through six**. The final conversion must decode the six-word accumulator into the caller’s destination on success. The native context fixture checks both the ordinary named group and a duplicate, including `n`, `R² mod n`, `n0` and a base of each input width. [Context fixture](context.c) · [Observed values](context.py)

HOL Light checks that the initial encoded identity is `R−n`, the canonical range, the Montgomery product and decoding laws, five successive squarings, and the digit-scan induction. The checker specializes that induction to the digits it extracted from the ELF, proves their value equals `n−2`, and replays the predecessor’s prime certificate and Fermat theorem. The final closed theorem identifies the decoded scan result as `inverse_mod n_384 s` for every valid scalar. The kernel checks the axiom set and closed exports. [HOL article](window.ml)

Eight isolated instruction mutations exercise identity construction, precomputation, gather selection, cross-limb extraction, squaring, the final output pointer, the modulus pointer and the multiplication wrapper’s output top. The native replay uses the unmodified linked routines and checks all 42 ordinary inverse values from the predecessor against independent extended-Euclidean results. The proofs use the documented disjoint object model, the four aligned stack layouts and ordinary OpenSSL helper and ABI framing. They establish the fixed exponent and operation sequence. Cycle counts, processor leakage, remote release identity and the complete ECDSA verdict require separate evidence.

## Replay

Use the same ELF, native OCaml/HOL Light toolchain, LLVM disassembler, clang, LLD and QEMU described in the inverse predecessor. The checker checks all 2,201 pinned HOL source files and builds its article from scratch. Set `TMPDIR` to a writable executable filesystem for the linked native fixtures and HOL build.

```sh
ulimit -s unlimited
python3 -B proof/client-p384-inverse-window/check.py /path/to/nitro-client \
  --hol /path/to/hol-light --clang /path/to/clang \
  --lld /path/to/ld.lld --qemu /path/to/qemu-aarch64 \
  > /tmp/p384-inverse-window.json
cmp /tmp/p384-inverse-window.json proof/client-p384-inverse-window/evidence.json
```
