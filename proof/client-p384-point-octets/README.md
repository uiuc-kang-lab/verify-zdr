# SEC 1 signer-key decoding on the selected ARM64 client

For a certified signer key, the selected Nitro client passes the original bytes and their 49- or 97-byte length to OpenSSL. On the P-384 Montgomery group, the linked public decoder at `0x3c9ca4` selects the prime-field decoder at `0x3d0e50`. Its field-setting calls receive the integers in the following table. The theorem covers arbitrary coordinate bytes. [Original client handoff](../client-p384-caller-width/README.md) · [Rust OpenSSL call](../client-p384-verdict/README.md) · [Checked instructions and receipt](evidence.json)

Here `p = 2^384 − 2^128 − 2^96 + 2^32 − 1`. X is the unsigned big-endian integer in bytes `[1,49)`. Y, when present, is the unsigned big-endian integer in bytes `[49,97)`. Byte zero is the tag.

| First byte | Exact width | Native result through the next setter | Application certificate encoding |
| --- | --- | --- | --- |
| 02, 03 | 49 | If X < p, calls `EC_POINT_set_compressed_coordinates(group, point, X, tag & 1, ctx)` at `0x3c9ad0`. | Admitted when X < p |
| 04 | 97 | If X < p and Y < p, calls `EC_POINT_set_affine_coordinates(group, point, X, Y, ctx)` at `0x3c73f4`. | Admitted when both coordinates are below p |
| 06, 07 | 97 | Uses the same affine setter when both coordinates are below p and the tag's low bit equals Y's low bit. | Rejected |
| 00 | 1 | Tail-calls the infinity setter. | Rejected |
| All other tags, mismatched lengths, failed bounds or hybrid parity | Any | Returns zero. An empty slice returns zero before reading its first byte. | Rejected |

The application encoding predicate checks the representation. Point construction and the subsequent curve and infinity tests establish the additional point properties. The raw decoder can reach an affine setter with an off-curve pair or a compressed setter with a nonsquare curve right-hand side. [Source encoding predicate](../../tee/boundary/src/p384_signature.rs) · [Native signature verdict](../client-p384-verdict/README.md)

The checker executes the original AArch64 instructions with Triton. It binds the authenticated method's default-octet flag, field type 406 and null method override. For each 48-byte import it checks the original slice address, width, destination and all input bytes. It checks the sign of each comparison against the group's field, the parser's scratch-object dataflow, and the setter's original group, output point and context. The native `BN_is_odd` result agrees with the low bit of the imported coordinate for zero and positive normalized BIGNUMs. The rejected paths restore the original SP and integer callee-saved registers. [Instruction execution](octets.py) · [Integer import](../client-p384-import/README.md) · [Unsigned comparison](../client-p384/SCALARS.md)

Z3 and Bitwuzla check that exactly one of the 26 input classes applies to every 64-bit length, 8-bit tag and pair of 384-bit coordinates. They check each feasible class against its claimed outcome. Eleven instruction changes disrupt dispatch, length selection, import bounds, field comparison, parity or setter arguments. Independent QEMU runs on `cortex-a53` and `max` each exercise 1,876 distinct inputs through both the native certificate encoding predicate and OpenSSL decoder. The fixtures cover all 256 tag bytes, field boundaries, both compressed parities, hybrid forms and invalid widths. A successful OpenSSL decode is re-encoded into its uncompressed coordinates and compared with independently calculated P-384 arithmetic. [Public fixtures](fixtures.py)

The theorem uses the selected ELF `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`, disjoint mapped input and scratch objects, an aligned stack, a compatible group and point both identifying curve 715, and a supplied live context. It requires the group's field object to contain p and report 384 bits, successful scratch acquisition and normalized integer imports, the proven comparator's ordinary storage conditions, and ABI-respecting error and cleanup helpers. Numerical coordinate installation, compressed-point square roots, subsequent public-key checks and deployment approval retain their own obligations. [Selected numerical verification scope](../client-p384-equation/README.md)

With the pinned Triton wheel, AArch64-capable Clang, LLD and QEMU, replay from the repository root.

```sh
python3 -B proof/client-p384-point-octets/check.py "$PINNED_CLIENT_ELF" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU_AARCH64" > /tmp/p384-point-octets.json
cmp /tmp/p384-point-octets.json proof/client-p384-point-octets/evidence.json
```
