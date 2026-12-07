# Snow public-key derivation

The candidate Snow setter at `0xb41bd0` stores the private input and computes a public key through Dalek’s fixed-base Edwards routine. The candidate ELF SHA-256 is `dbba84e4c17c22c175e27686d6065210f7401ea0ff3ccf873e4cfa6e14aaf07d`.

| Checked native region | Result |
| --- | --- |
| `mul_base_clamped` through its first call, then both call/return boundaries | The routine clamps its scalar, copies all 160 pinned Edwards basepoint bytes to the scalar-multiplication inputs, dispatches the completed point to projection and restores the caller’s frame. The bound basepoint projects to Montgomery coordinate 9. |
| Edwards scalar multiplication, offsets 48 through 740 | From 32 input bytes, the machine forms 64 nibbles and runs all 63 signed-digit carry steps. Reading the 64 resulting bytes as 63 signed digits and one unsigned final digit reconstructs the input integer exactly. |
| `EdwardsPoint::to_montgomery`, entry through return | For arbitrary five-limb Y and Z with limbs below $2^{52}$, the machine writes the canonical 32-byte encoding of $(Z+Y)/(Z-Y)$ in the field modulo $2^{255}-19$. It writes zero when the denominator is zero. The proof covers the four native arithmetic calls, the standalone field encoder, and the callee-saved registers. |

The linked scalar proof now connects all 64 signed digits to the returned extended point through the actual table, signed selection, doublings, additions and coordinate conversions. The wrapper projects that point to the canonical RFC 7748 result at coordinate 9. Its provider theorem records the Noise caller's buffer placement and ABI. [Native scalar, projection and provider proofs](native-edwards-scalar.md#standard-rfc-7748-result)

The independent QEMU check runs 36 consecutive pairs of real Snow setter calls. It checks the 64-byte object after installation and again after the zero-key reset. Two installation answers come from RFC 7748 §6.1. The remaining cases use boundary values and deterministic SHA-256-derived inputs. A further 41 calls test raw projective conversion against modular arithmetic, including zero denominators and 52-bit limbs.

Run the checks from the repository root with the candidate ELF and the authenticated tool directory.

```sh
python3 experiments/static-sha256/check_edwards.py candidate.elf --tools /path/to/pinned-tools
python3 experiments/static-sha256/check_edwards_vectors.py candidate.elf
```

The vector runner takes optional `--clang`, `--lld` and `--qemu` paths. Its linker driver accepts `-flavor gnu`. The candidate’s original mapped segments are checked byte-for-byte before execution.
