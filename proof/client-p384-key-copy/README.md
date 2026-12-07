# The public point installed by the ARM64 ES384 verifier

At the Nitro verifier’s successful point-decoder continuation, `0x38f618`, let X19 hold the ordinary secp384r1 group and X21 its decoded public point. On the successful construction and validation path, the point read by the ECDSA callback at `0x3cb98c` is an independent allocation containing the same X, Y, Z, curve ID and unit-Z hint. The subsequent two-scalar multiplication uses this point as Q at `0x3cbc84`. Thus a valid Jacobian representation of a mathematical point Q at entry represents the same Q in the verification equation. This result applies to the linked client with SHA-256 `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`. [Replay receipt](evidence.json) · [Equation and scalar data flow](../client-p384/SCALARS.md)

## Checked native path

| Stage | Positive-path result |
| --- | --- |
| Rust `EcKey::from_public_key` | The linked constructor allocates a 104-byte zeroed key, attaches the default method and calls the native group setter. The duplicate group is published at key offset 24. |
| `EC_KEY_set_public_key`, `0x3c57c0` | The ordinary method has a null custom setter. The routine frees the fresh key’s null previous point and calls `EC_POINT_dup(source, key.group)`. Success publishes the returned duplicate at key offset 32. The group and point setters together advance the fresh key’s change counter to two. |
| `EC_POINT_new` and `EC_POINT_copy` | The group method initializes one fresh 48-byte point and three independent 24-byte `BN_new` descriptors. The copy wrapper checks method/curve compatibility. The selected method calls `BN_copy` separately on matching X/Y/Z descriptors at `0x3d340c`, `0x3d341c` and `0x3d342c`. It copies the source’s full 32-bit hint and NID. |
| `BN_copy` and ordinary `bn_expand2` | For each logical width 0–6, the result retains every live symbolic limb, top and sign. For a positive width n, the fresh destination requests exactly n words of 8 bytes, installs that pointer and capacity, and executes the linked musl `memcpy` for 8n bytes. For zero, the destination retains a null backing pointer and copies the metadata without reading the source’s limb pointer. |
| Key validation and signature | The Rust result carries the constructed key to `EC_KEY_check_key`. The selected native implementation calls the ordinary public check with that key and a fresh context. A successful quick check, a copied group with cofactor one, and the key’s null private component select the success return. Successful signature-input conversions carry the same key through the Rust verification wrapper and both ECDSA method tables. The callback’s getter reads key offset 32. |

The caller proof executes 460 ARM64 instructions and checks the address of every native read and write. The seven coordinate proofs execute 28–89 instructions each, including actual allocation routing and byte movement. They apply independently to each of the three coordinates, so their logical widths may differ. The solver checks equality of each complete 384-bit little-endian value, with words beyond the logical top excluded. Bitwuzla and Z3 both check that every positive case has a witness and that the negated claim has none. A further replay of the existing 33 callback cases establishes how the getter’s result enters the comparison. [Caller](route.py) · [Coordinate copy](coordinate.py) · [Address and frame checks](key_machine.py)

## Premises

- The input point has the ordinary Montgomery method and curve ID 715. Each nonnegative coordinate has a valid ordinary BIGNUM with logical width from zero to six and sufficient readable capacity. Source flag bit 4 (`BN_FLG_CONSTTIME`) is clear. The hint may contain any 32-bit value. The mathematical interpretation requires a valid input representation and a correct source hint.
- The checked address geometry allows relocated disjoint object and limb allocations, a valid aligned nonwrapping stack, fixed linked method tables, and the original default key method. The constructor’s zero allocations and the requested limb allocations succeed and return fresh, adequately sized storage. The group constructor/copy provides a live ordinary duplicate with the same method, NID and canonical cofactor one. The ex-data initializer and context lifecycle preserve live key/point fields under their normal ABI and storage contracts. Summarized calls may destroy volatile registers and stack contents below their calling SP. [Earlier group construction and copy evidence](../client-p384-order/README.md)
- The remaining key-validation predicate is `ossl_ec_key_public_check_quick(key,ctx)` at `0x3c5294`. Its successful return must preserve the live point. The byte-to-point decoder must supply the input representation at the entry cut. The later successful scalar and signature constructors must frame the key and its point. This article establishes data flow across those boundaries. Separate results describe scalar import and the arithmetic used by the signature verifier. [Scalar inputs](../client-p384-import/README.md) · [Point multiplication](../client-p384-point-mul/README.md)

The executable fixture decodes ten public SEC1 points on each of two QEMU CPU profiles. It uses the real key-check routine, compares the live coordinate words and backing addresses, changes the source point to infinity, and serializes the key’s duplicate. All twenty encodings equalled their original inputs. The X/Y/Z tops observed were 6/6/3, and source flag bit 4 was clear in each case. Eight single-instruction mutations lose the required copy, publication, allocation or retrieval property. The fixture covers those public inputs. The symbolic proof covers the stated ordinary storage family. [Native fixture](public.c) · [Input generation and expected values](key_vectors.py)

## Replay

Use Python 3.12, `triton-library==1.0.0rc4` with both solvers, the repository’s native Python dependencies, an AArch64-capable clang, LLD and qemu-aarch64. Supply the pinned client ELF and a scratch directory large enough for its load segment fixture. The portable JSON records the ELF, exact native text and method-table hashes, predecessor receipts, proof source hashes, symbolic checks, mutation diagnostics and public outputs.

```sh
python3 -B proof/client-p384-key-copy/check.py "$CLIENT" \
  --clang "$CLANG" --lld "$LLD" --qemu "$QEMU" --tmpdir "$SCRATCH" \
  > "$SCRATCH/p384-key-copy.json"
cmp "$SCRATCH/p384-key-copy.json" proof/client-p384-key-copy/evidence.json
```
