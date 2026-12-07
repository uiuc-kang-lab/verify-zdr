# Native Edwards scalar multiplication

Dalek's linked AArch64 scalar multiplier at `0xb47268` constructs eight projective Niels multiples of its input, recodes the scalar into 64 signed radix-16 digits, then consumes the digits from most significant to least significant. The incoming extended point and scalar are in X0 and X1. X8 supplies the output buffer. The scalar routine reserves a 2,016-byte frame.

| Native instructions | Checked interface |
| --- | --- |
| Entry and lookup-table call | The scalar routine saves the caller's registers and passes its stack pointer as the destination of the complete native table constructor. One execution theorem continues through the real return, the 163-instruction nibble expansion and all 63 native carry steps. It reaches offset 740 with the eight exact table rows, all 64 physical signed digits, the seed and the outer return context. |
| First selector call at offset 820 | The scalar routine initializes the four coordinates of the Edwards identity, loads the highest digit and passes the table, destination and digit to the linked signed selector. The two initialization vectors at `0xad4fc0` are checked against the pinned ELF. |
| Doubling calls at offsets 960, 1072, 1184 and 1296 | All 16 conversion dispatches pass the correct source coordinate pairs to the linked field multiplier. Each of the four doubling dispatches copies all fifteen radix-51 limbs (120 bytes) of the three projective coordinates and branches to the linked point doubling routine with the completed-point destination. |
| Lower selector at offset 1436, addition and loop branch | The 19-instruction selector handoff moves all 160 bytes of the extended point and loads the current digit from stack offset 1280 plus the counter. The first and lower-window additions call the real point-add routine. The checked branch repeats with the decremented counter or falls through to final conversion. |
| Final conversion and return | Four complete linked field multiplications write the precise radix-51 limbs of AD, BC, CD and AB into the caller's 160-byte output. The same execution continues through the six-instruction epilogue, restores the caller’s registers and stack pointer, and returns to its saved address with the computed coordinates in memory. |

The sign and magnitude passed to the selector correspond to each signed byte from −8 through 8. The Horner invariant relates the actual 64 stack digits to the scalar consumed by the loop. Multiplying the running coefficient by 16 and adding the next digit gives the original scalar after all 63 lower windows.

The native scalar multiplier also runs directly under QEMU on 34 independently scaled projective instances. The inputs cover the identity, the first 27 multiples of the linked Edwards25519 basepoint, and the order-two point (0, −1). The scalar cases include zero, radix-16 carry boundaries, 2²⁵⁴, 2²⁵⁵−1 and 15 deterministic SHA-256-derived scalars, and both even and odd multiplication of the order-two point. An independent affine implementation checks all four output residues and the returned limb bounds.

Run the proof and the native cross-check from the repository root.

```sh
python3 experiments/static-sha256/check_edwards_scalar.py candidate.elf --tools /path/to/pinned-tools
python3 experiments/static-sha256/check_edwards_scalar_vectors.py candidate.elf
```

## Group operations and fixed-base return

The scalar entry theorem now continues through the first signed lookup at offset 824 and the first native point addition at offset 844. Its table and digit come from the preceding native table constructor and recoder. For both the first and lower windows, the selector-to-addition theorem executes the actual row scan, signed Niels conversion and linked point addition. The first addition starts from the Edwards identity and returns to offset 844. The lower addition preserves its incoming extended coordinates through the selector and returns to offset 1456.

Each internal coordinate conversion computes AD, BC and CD through the linked field multiplier. The extended conversion also computes AB. At all four doubling sites the caller copies the corresponding 15 projective limbs and the linked point doubling returns the completed coordinates. The range theorem covers every initial and lower-window addend and the accumulator after any of the 63 rounds. A separate coordinate theorem identifies all four accumulator residues after every round with four projective doublings followed by addition of the signed table multiple. Magnitude zero gives neutral Niels coordinates, and negation swaps Y+X and Y−X and negates 2dT.

The ten 128-bit loads in the fixed-base wrapper give the Edwards25519 generator with Z = 1 and T = XY modulo 2²⁵⁵−19. The 4,864-byte scratch layout supplies both the scalar multiplier's table layout and the Montgomery converter's inversion layout. Once the scalar routine has returned bounded Y and Z, a single native theorem follows the wrapper through the full converter, including the linked field inversion, canonical 32-byte output and restoration of the wrapper’s saved registers and return address. The independent executable checks also cover 72 Snow setter calls and 41 raw extended-point projections.

The counted-loop theorem executes all 63 lower windows, from offset 852 through the fallthrough at 1468. Each window performs four native doublings, converts the accumulator with four linked field products, selects the next signed row and calls the linked point addition. After 252 point doublings and 63 lower additions, X22 contains −1 and the completed coordinates equal the 63rd recurrence value. All eight constructed rows and the 64 signed bytes survive. The kernel proves preservation of X19 and the eight caller spill slots over the two writable stack intervals. Four final field products convert the exhausted accumulator and return all four exact outputs through the real epilogue.

For every raw 256-bit value the 64 signed bytes, evaluated with the loop’s multiply-by-16 recurrence, reconstruct the scalar exactly. The sign calculation agrees with the Edwards inverse on extended coordinates, including the negated T coordinate.

`CANDIDATE_EDWARDS_SCALAR_COMPLETE` begins at the arbitrary-base scalar multiplier’s external entry. It constructs the eight multiples, processes the highest digit and 63 lower windows, writes four extended coordinates, restores all eight saved registers and returns through the actual epilogue.

`CANDIDATE_FIXED_BASE_COMPLETE` composes the outer clamp and the linked generator with this entire native multiplication and the full Montgomery conversion. It preserves the outer frame and projection instructions across every scalar write. It returns the canonical 32-byte value obtained from (Z+Y)/(Z−Y) for the computed coordinates, including zero for a zero denominator. Each theorem requires its actual instruction images and concrete buffer layout. [Complete table constructor](native-edwards-table.md) · [Group arithmetic](native-edwards-group.md)

## Standard RFC 7748 result

For every 32-byte scalar, the fixed-base routine returns the canonical little-endian encoding of HOL Light’s `rfcx25519(val raw,9)`. The linked basepoint represents the standard Edwards25519 generator. At each signed radix-16 window the four doublings and signed addition agree with the Edwards group operation. The 64 digits reconstruct the clamped scalar. The standard Edwards-to-Montgomery map sends this generator to Curve25519’s point with u-coordinate 9.

The projection proof identifies the machine’s computation of (Z+Y)/(Z−Y) with the standard field division, including the exceptional points. The caller theorem covers the real instruction images, a 4,864-byte scratch region, the mutable input and the 32-byte output. It restores the stack and the callee-saved registers.

```sh
python3 experiments/static-sha256/check_edwards_standard.py candidate.elf --tools /path/to/pinned-tools
```

## Noise provider call

The Noise caller reserves 4,992 bytes, passes its scalar at offset 4,896 and writes its public output at offset 4,928. Each handoff supplies the same linked code, generator and field constants. The checked image projection takes twelve instruction ranges from the 9,464-byte Dalek text and reconstructs the 396-byte memcpy implementation from the bound 188-byte prefix and 208-byte suffix. The two field-constant and generator snapshots supply the program's literal reads.

`CANDIDATE_NOISE_WRITER_FIXED_BASE_RULE` discharges the shared application rule for every scalar, aligned scratch address and return address satisfying its concrete separation conditions. It returns the application's `x25519_rfc7748_value scalar (word 9)` and preserves the caller's ABI. The comparison uses both standard results in one HOL theory. The linked Edwards fixed-base computation and the application's Montgomery-ladder reference each equal the standard numerical function at u = 9.

```sh
python3 experiments/static-sha256/check_edwards_provider.py candidate.elf --tools /path/to/pinned-tools
```

## Equality of two native public outputs

`CANDIDATE_EDWARDS_PROVIDER_TWO_PUBLIC_OUTPUTS` runs the real fixed-base routine twice, with independently chosen scalar inputs, stack placements and return addresses. For each call the theorem reads the 32 actual little-endian output bytes at stack-base offset 4,928. A separate construction exhibits an entry state for every scalar and return address at every admissible stack placement. `CANDIDATE_EDWARDS_TWO_PUBLIC_EXECUTIONS` uses these states at a concrete stack address and proves that both calls return for every pair of scalar inputs and return addresses.

For raw scalar values `s` and `t`, put `i = (s mod 2^254) div 8`, `j = (t mod 2^254) div 8`, and let `l` be the order of the Edwards25519 generator. The two output buffers compare equal exactly when either of these tests succeeds.

- `(2^251+i) mod l = (2^251+j) mod l`
- `((2^251+i)+(2^251+j)) mod l = 0`

The second case accounts for opposite group elements with the same Montgomery coordinate. The native sampling-vector command also checks 2,025 ordered comparisons across 45 selected indices, including 40 opposite-sign pairs.

```sh
python3 proof/public-key-sampling/check_fixed_base_vectors.py candidate.elf
```

## Exact probability for observed return bytes

For two independent, uniformly drawn 32-byte inputs, the probability that the native output buffers coincide is

```text
(2^251 + 27742317777372353535851937790883648493 + 1) / (2^251)^2
```

The sample space contains all `2^512` ordered pairs of input byte strings. The event contains exactly `(2^251 + 27742317777372353535851937790883648493 + 1) × 32²` pairs.

The observation harness supplies the real provider ABI and code images, an aligned stack at `0x10000000`, and an aligned return address at `0x10000` containing the AArch64 `UDF #0` instruction. The output is the 32-byte memory read at stack-base offset 4,928 in a return state reached by a finite sequence of actual `arm` steps. The model stops at the observer before a caller can overwrite the output. Every 256-bit scalar has an initialized state, and every admissible initial state reaches a return. All reachable terminal returns have the same bytes for that scalar. The collision event asks whether both independent calls have a common observed output. The proof transfers the uniform input count after establishing this physical output property. The distributional result assumes independent uniform seeds.
