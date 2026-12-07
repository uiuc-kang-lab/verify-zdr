# Public-key encodings admitted by the selected certificate parser

The ARM64 client's certificate profile returns a signer-key span only after the native Rust filter accepts its bytes. A 49-byte key must start with 02 or 03 and contain a 48-byte big-endian X less than the P-384 field prime. A 97-byte key must start with 04 and contain two such coordinates, X and Y. Zero is in range. Equality to the prime fails. Every other width fails before the filter reads a byte. These conditions establish the format and coordinate bounds. Decoding the indicated finite curve point, including the compressed square root, requires the subsequent OpenSSL operations. [Native predicate](filter.py) · [Numerical signature theorem](../client-p384-equation/README.md)

## What the native proof covers

The checker executes the original 68 instructions of `canonical_point` in Triton. Z3 and Bitwuzla separately prove the five length/tag partitions and the three coordinate loops. At each byte, the native flags record whether the prefix is less than or greater than the corresponding prefix of the linked read-only prime. Once a prefix differs, the loop skips the remaining byte loads and preserves its decision. For equal prefixes it compares both unsigned bytes. The proof allows every value of the two bytes and every iteration from zero through 47. Another 94 bit-vector lemmas per solver establish that appending a byte has exactly this effect on the unsigned big-endian comparison. The checker verifies the effective address and size of every load on each path, the absence of stores, the nonvolatile register frame, the normalized Boolean result and the return address. [Instruction and prefix proof](filter.py)

The profile prologue saves the return frame and retains the original DER slice, its length and the caller’s output pointer. The argument and frame proof follows those values through the parsing prefix to the DER BIT STRING descriptor and the enclosing public-key interval. [Profile entry and helper calls](origin.py) On the accepted path, the native caller matches its end against the expected end, checks that the contents are nonempty and begin with a zero unused-bit count, then passes exactly the following bytes to the filter. Every ordinary path that publishes a successful profile passes the filter's positive branch. The published fields at offsets 368 and 376 hold the checked content and end offsets. The shared epilogue restores its registers and returns without a store. The linked certificate checker uses them to pass the same SEC 1 bytes to signature verification. [Native profile span](profile.py) · [Certificate-link proof](../client-certificate-links/README.md)

This composition assumes stable, well-formed DER and live nonoverlapping input, output and stack storage as used by the profile. It takes DER's tag and range results at their interface, uses the ordinary AArch64 call/return convention, and models the subsequent validity, extension and signature parsers by their return values and output regions. A Rust panic helper is non-returning. It makes no assumption about the mathematical validity of a point that merely passes the range predicate.

## Replay

Use the selected ARM64 Linux client ELF and the Triton and Capstone versions used for the native certificate proofs. From the repository root run

```sh
python3 -B proof/client-p384-canonical-point/check.py "$PINNED_CLIENT_ELF" --check
```

The portable receipt pins the client, proof inputs, solver library, decoder and predecessor receipts. Three deliberately false instruction-level claims must each have a solver counterexample. [Receipt](evidence.json)
