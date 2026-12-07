# Order inversion in the revised ARM64 signature callback

The revised development client uses the default secp384r1 order-inversion method. After the earlier range check admits `0 < s < n`, the linked callback at `0x3cbbb4` invokes the inverse routine with its destination, the signature scalar, the group and the current scratch context. The routine constructs the six-word exponent `n − 2`, checks the group's Montgomery context and passes the original operands to the five-bit exponentiator. The checker follows 22 wrapper paths and eight Montgomery setup paths. These include missing context data, a failed scratch allocation, failed limb growth and a false arithmetic return. [Earlier scalar admission](scalar-import.json) · [Verifier](order_inverse.py) · [Revised-client evidence](order-inverse.json)

For each ABI stack residue 0, 16, 32 and 48 modulo 64, the checker tracks the source of every limb in the selected table values. The same 77 gathers supply the same 486 ordered six-word products, and node 487 goes to the final decoder. The extracted graph agrees with the graph in the archived HOL Light certificate for computing the modular inverse. At each of the 488 dynamic conversion or product returns in the executed schedule, forcing the helper to return failure takes the cleanup path, restores the stack and returns failure. These are checks of the linked caller under helper contracts. [Graph and arithmetic theorem](../client-p384-native-contract/README.md) · [Window and cleanup model](../client-p384-inverse-window/schedule.py)

The replay additionally invokes the revised client's linked inverse under QEMU on 42 public scalars. All 42 outputs matched an independent modular inverse. Fourteen instruction substitutions and a change to the final operand in the extracted graph were rejected. The archived HOL theorem is reused by graph identity. This replay leaves open the revised binary's general conversion and Montgomery multiplication contracts, including the aliased six-word writes. It assumes the documented valid storage, ABI, scratch and group setup contracts. Point arithmetic and the complete signature verdict remain separate obligations.

## Replay

Use the same LLVM, QEMU, linker and solver as the revised scalar-import check. The script checks their digests and the client digest.

```bash
source scripts/env.sh
python3 -B proof/v2-arm64/order_inverse.py /path/to/revised/nitro-client \
  "$(dirname "$ZDR_VERUS")/z3" --clang /usr/bin/clang-19 \
  --lld "$(rustc --print sysroot)/lib/rustlib/x86_64-unknown-linux-gnu/bin/rust-lld" \
  --qemu /usr/bin/qemu-aarch64 > /tmp/revised-order-inverse.json
cmp /tmp/revised-order-inverse.json proof/v2-arm64/order-inverse.json
```
