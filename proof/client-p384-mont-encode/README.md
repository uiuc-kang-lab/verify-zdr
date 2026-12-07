# Native forward Montgomery conversion for P-384

The selected ARM64 client’s `bn_to_mont_fixed_top` and `BN_to_montgomery` convert an unsigned canonical operand `a` to `a × 2^384 mod M` for the P-384 group order or field prime. The fixed-top entry returns six physical limbs and a nonnegative sign. The public entry normalizes that same result. The proof covers normalized scalar widths zero through six, including in-place conversion of the scalar. The generic arithmetic route composes with the successful word-reduction contract below. [Checked execution](encode.py) · [Proof and receipt](check_encode.py) · [Evidence](evidence.json)

**Both selected contexts have a six-word physical `RR`.** With `R = 2^384`, the order’s `R² mod n` occupies six significant words. The field’s `R² mod p` has 257 significant bits and occupies five significant words, with a zero sixth word in the selected group. The checker separately covers a normalized five-word field `RR`. These representations have the same value but select different native multiplication paths. The native fixture reads the field and order contexts from the ordinary named group at offsets 120 and 144, and observes the three physical tops as 6, 6 and 5. [Original-client fixture](public.c)

| Input and context | Linked route |
| --- | --- |
| Input top six, selected order or field | Both factor descriptors have physical top six. The selected wrapper calls the separately verified six-word multiplier with the original input, the context’s `RR`, modulus and low-word inverse. [Six-word multiplier](../client-p384-mont-product/README.md) |
| Input top zero through five, selected order or field | The wrapper requests a separate temporary. Distinct factors enter `bn_mul_fixed_top` and the ordinary product path. Zero has a zero-width product. Each positive-width result has the sum of the **physical** operand widths, including any high zero limbs. |
| Distinct input top zero through six, five-word field `RR` | Every input uses the ordinary product path. A six-word scalar produces an eleven-word temporary, including any unused high words. |
| Input is the context’s exact `RR` descriptor | The two selected six-word contexts use the six-word square. The normalized five-word field context enters `bn_sqr_fixed_top` and `bn_sqr_normal`. The checker executes the square-word, multiplication, doubling and carry instructions on the field’s exact `RR` and proves that the ten-word temporary equals `RR²`. Equal mathematical values in distinct descriptors continue to use the distinct-factor route. |

The checker follows the actual schoolbook loop and verifies each multiplication row’s factor, source addresses, width, accumulation, carry and output addresses. It instantiates the frozen word-operation proof with the actual `RR` limbs. At the reduction entry it reconstructs the written limbs as a single unbounded integer and proves `T = a × RR`. The solver checks a concrete witness for each domain and proves equality without input-range restrictions. A separate range theorem gives `0 ≤ T < M × R` for canonical inputs. Together with the reducer’s canonical output relation, the checker proves that the destination value is exactly `a × R mod M`. [Ordinary native integer product](../client-p384-products/README.md) · [Range and composition checks](check_encode.py)

## Word-reducer handoff

At `0x3a8398` the wrapper calls the original `bn_from_montgomery_word` at `0x3a83d4`. The receipt identifies the entry and hashes its 676 linked bytes. The call passes the following physical objects.

| Register | Object passed by the actual wrapper |
| --- | --- |
| `X0` | Requested output BIGNUM. It can be the original scalar and is distinct from the writable product scratch. |
| `X1` | Live writable scratch containing all words of `T` in low-word-first order. Its old top is zero or the physical width sum, at most eleven for these conversion paths, within the reducer’s twelve-word input domain. Its sign is zero and its capacity covers its old top. |
| `X2` | The same stable Montgomery context that supplied `RR`. It has a six-word, nonnegative modulus descriptor at offset 24 and a matching negative inverse word at offset 72. |

The word-reducer contract requires successful scratch and result expansion and valid nonoverlapping writable storage. On success it gives a six-word, nonnegative output with value `T × R⁻¹ mod M` when `T < M × R`. This article checks the caller’s side of that contract and its numeric use. The reducer body has separate evidence. The selected context must contain the correct modulus, `RR` and `n0`, and the proof uses ordinary OpenSSL context, allocation, storage-preservation and ABI framing. The focus is forward conversion with the right operand bound to the context’s `RR`. [Reducer ABI and native routine hash](evidence.json)

The 90 successful machine classes comprise 76 ordinary-product paths, 12 six-word paths and two five-word field-square paths. They cover 497 distinct original instruction addresses, both entry points, separate output, scalar-in-place output and exact-`RR` input. Seven failure schedules check propagation of allocation and reducer failures at the fixed-top entry. Five isolated instruction mutations are rejected, and an incorrect identity-conversion formula has a counterexample for each modulus. The independent native fixture checks all 96 bytes of each integer product, all 48 bytes of each converted value, and its returned physical top and sign, over 174 original-client calls. [Fixture comparison](encode_vectors.py)

## Replay

Use the selected client ELF, Capstone 5.0.6, the pinned Z3, and the native tools identified in the predecessor receipt. The checker verifies the binary and tool hashes before its proofs. Supply a writable executable temporary filesystem for the AArch64 fixture.

```sh
python3 -B proof/client-p384-mont-encode/check_encode.py /path/to/nitro-client \
  --solver /path/to/z3 --clang /path/to/clang --lld /path/to/ld.lld \
  --qemu /path/to/qemu-aarch64 --tmpdir /path/to/scratch \
  > /tmp/p384-mont-encode.json
cmp /tmp/p384-mont-encode.json proof/client-p384-mont-encode/evidence.json
```
