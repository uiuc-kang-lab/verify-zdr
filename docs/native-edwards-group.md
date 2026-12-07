# Native Edwards group operations

Snow derives a public key from its static private input by calling the candidate Dalek fixed-base multiplier. The multiplier recodes the clamped scalar, constructs a point table, and applies a signed radix-16 scalar multiplication. This suite checks two arithmetic routines shared by that computation on the candidate AArch64 ELF with SHA-256 `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d`.

| Native result | Arithmetic and ABI |
| --- | --- |
| `CANDIDATE_EDWARDS_ADD_ABI` | The 628-byte addition at `0xb46ff4` takes an extended point and a projective Niels point. The proof executes the linked field multiplier four times and follows the call through its actual return with all callee-saved registers restored. |
| `CANDIDATE_EDWARDS_DOUBLE_ABI` | The 568-byte doubling routine at `0xb467b0` receives projective X, Y and Z. It calls the linked repeated-squaring routine four times at exponent one, stores four completed-point coordinates and returns with all callee-saved registers restored. |
| `CANDIDATE_EDWARDS_SIGNED_DIGIT_BOUNDS` | All 64 actual digit bytes returned by the native recoder have signed values from −8 through 8 when the input scalar is below 2²⁵⁵. The recoder’s returned integer still equals its 32-byte input. |

Both arithmetic theorems specify the four output field residues and limb bounds accepted by subsequent multiplication. They use the bytes of the linked routines, stack alignment, disjoint memory regions, and explicit input-limb bounds. Addition reserves a 352-byte caller frame and a 224-byte leaf frame. Doubling reserves 320 and 96 bytes. Each writes its 160-byte result at the caller’s destination.

The polynomial lemmas compare these outputs modulo 2²⁵⁵−19 with extended-projective Edwards formulas for a = −1. For addition, the Niels coordinates of the second input are (Y+X, Y−X, Z, 2dT). Converting the returned completed point gives the usual addition coordinates with a common projective factor of four. The doubling polynomial uses only X, Y and Z.

The complete static setter proof still requires linked table construction, signed selection, repeated coordinate conversion, and the native scalar loop through its return. The existing entry and projection proofs cover the two ends of that path. [Fixed-base wrapper and projection](native-edwards-setter.md)

Run the two checks from the repository root.

```sh
python3 experiments/static-sha256/check_edwards_group.py candidate.elf --tools /path/to/pinned-tools
python3 experiments/static-sha256/check_edwards_group_vectors.py candidate.elf
```

The QEMU check runs 53 additions and 53 doublings and compares all 424 output field elements with independent modular arithmetic. It includes all-zero limbs, radix boundaries and deterministic full-width limb vectors. The driver checks the returned limb bounds in each case.
