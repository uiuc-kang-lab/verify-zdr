# ES384 verification from encoded signer-key bytes

For the selected client’s numerical ES384 verification path, the HOL Light judgment now starts with the raw signer-key bytes, the 48-byte digest, and the single 96-byte wire signature. The first 48 signature bytes encode r and the final 48 encode s. It accepts exactly when those signer-key bytes identify a unique finite point Q on the standard P-384 curve and there is a unique finite signature witness K for that Q. This result joins the mathematical SEC1 decoder to the expression recovered from the selected callback at `0x3cb934`. The pinned Linux ARM64 ELF has SHA-256 `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38`. [Raw-signature theorem](raw_signature.ml) · [Encoded-key theorem](encoded.ml) · [Proof receipt](evidence.json)

Write e, r and s for the unsigned big-endian values of the digest and signature components. The witness predicate requires both scalars to lie strictly between zero and the group order n. It requires the affine x-coordinate of K to equal r modulo n, and the group equation **sK = eG + rQ** with the standard generator G. For such s, multiplication by s is invertible in the P-384 group. A supplied key encoding identifies at most one Q even before the signature is considered. [Numerical callback equation](../client-p384-equation/README.md) · [SEC1 wire relation](../client-p384-sec1-math/README.md)

## Checked statements

| Theorem | Result |
| --- | --- |
| `RAW_ES384_ACCEPTS_IFF` and `RAW_ES384_REJECTS_LENGTH` | The complete wire signature must be the ordered concatenation of two 48-byte components meeting the encoded-key and unique-witness predicate. Any signature length other than 96 returns zero. |
| `WIRE_KEY_DECODE` | A wire encoding and finite group membership characterize exactly the natural coordinate pair returned by the SEC1 decoder. The forms are 49-byte compressed and 97-byte uncompressed. |
| `P384_SIGNATURE_WITNESS_UNIQUE` and `P384_CALLBACK_UNIQUE_WITNESS` | For a group key Q, the recovered callback accepts exactly when a unique finite K meets the independent group equation, coordinate test and scalar bounds. |
| `ENCODED_ES384_REJECTS` | An invalid digest/component shape or absence of a finite wire key returns zero in the totalized numerical judgment. The cases include invalid SEC1 forms, noncanonical coordinates and failed curve or square-root tests. |
| `ENCODED_ES384_ACCEPTS_IFF` | The raw-input judgment accepts exactly under the unique key and witness predicate. The statement quantifies over every input list and has no assumptions. |
| `ENCODED_ES384_NATIVE_ROWS` | For a decoded key and correctly shaped signature inputs, the numerical two-row wNAF program has the same status. Its scalar-recoding premise specifies the independent Q and G digit values for in-range r and s. |

The checker binds the 40-byte `p384_signature::components` body at `0x51f008` and its call at `0x38f424`. The success return exposes the original pointer and that pointer plus 48, each with length 48. The existing import evidence follows those two slices through `0x38f6a4` and `0x38f6e4` to their respective BIGNUMs. [Split and import evidence](../client-p384-import/README.md)

The checker regenerates the linked callback expression from the frozen ELF, compares the complete recovered callback record with its numerical predecessor, loads both SEC1 articles, and replays the group and wNAF results in a single HOL kernel. It checks every exported theorem for free variables and hypotheses and checks the final axiom set. [Checker](check.py)

## Native scope

The proved status is a total mathematical function. Rejection of malformed input gives it value zero. After a successful decode and valid scalar ranges it retains the generated callback’s integer result, including affine failure at infinity. A native binding requires the actual parser to select the represented SEC1 form, import the coordinates and reach the matching mathematical decode or rejection. It also requires the point-validation, allocation and storage conditions of the applicable linked paths. For the key published by the ordinary setter, the key-copy proof checks X/Y/Z, the unit-Z hint and the verifier’s point getter. That proof requires a successful ordinary quick key check that preserves the live key. [Point publication and physical copy](../client-p384-key-copy/README.md)

The scalar and digest imports, row construction, completed blinding draw, adequate arithmetic scratch, correct numerical leaves, usable ABI frames and ordinary completion retain their established contracts. The numerical decision is computed by the recovered expression. Native validation outside the stated conditions, duration or probability of completion, certificate policy and device issuance remain separate obligations. [Native equation scope](../client-p384-equation/README.md)

## Replay

Use the pinned ELF, stock HOL Light revision and OCaml environment from the numerical callback article. The command below starts a fresh kernel. The same `--hol-fifo`, `--hol-shared` and repeated `--hol-include` options as that article support a ring checkpoint which reconstructs the four stock P-384 sources before the application proofs.

```sh
python3 -B proof/client-p384-encoded-equation/check.py "$CLIENT" --hol "$HOLLIGHT_DIR" \
  > "$SCRATCH/encoded-equation.json"
cmp "$SCRATCH/encoded-equation.json" proof/client-p384-encoded-equation/evidence.json
```
