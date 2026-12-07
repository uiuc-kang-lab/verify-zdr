# Exactly when do the native attestation time checks pass?

For a nonzero parsed attestation timestamp `t` in milliseconds, the stock ARM64 client's time checks pass at each whole Unix second `s` in the following inclusive interval. There must be 1–16 parsed CA profiles and a separate signing-leaf profile. Each `begin` and `end` is that profile’s Unix-second bound. An empty interval or a zero timestamp gives no eligible second.

```text
lower = max(0, ceil((t - 30000) / 1000), every begin)
upper = min(floor((2^64 - 1) / 1000), floor((t + 300000) / 1000), every end)
```

The proof starts at the original claims-parser return and branches on its option tag. It proves the reject edges for a zero timestamp and an overflowing conversion from seconds. On the admitted path it proves the original multiplication, compares both unsigned distances, and identifies the branch into certificate verification. The independent calculation widens the additions so the limits also hold near `UINT64_MAX`. The original caller passes X25 as the time argument. The path routine saves this value in its frame and the three reached time checks use that slot for the first CA, every subsequent CA iteration and the leaf. A date failure writes a null result with reason byte 4 before cleanup. [Machine transfer rules](machine.py) · [Origin of the sample](../client-approval-clock/README.md)

Z3 and Bitwuzla check the ARM64 transfer rules. Z3 proves the exact integer interval for each supported chain length. Nine private instruction mutations and two false interval formulas exercise the bounds. The machine cuts assume an ordinary fault-free execution with valid frames, parsed claim/profile representation, stable saved time and the returning nonoverlapping intermediate-profile copy. They characterize the time predicates encountered on this path. Parsing, signature and policy checks can independently reject an offer. Correct UTC, authorized issuance and the production clock’s distribution remain external. [Integer proof](interval.py) · [Source certificate and freshness theorem](../attestation-clock-window/README.md)

The genuine historical AWS COSE document contains four CAs and a signing leaf. A fixture loads the original client segments at their linked addresses, then invokes its original DER profile parser and complete path verifier with the embedded root. On both QEMU `cortex-a53` and `max`, 34 supplied seconds cover the ten certificate boundaries, their neighbors, the archived signing time, the epoch and large later values. The original functions returned the expected parsed validity intervals and either the 97-byte signing-key length or `Time`. The chain’s interval is `[1680004557, 1680015360]`. Intersecting it with the archived timestamp window gives `[1680004557, 1680004860]`. The original service-document check classifies this unrelated sample as `Document`. This is historical public evidence. [Fixture](sample.S) · [Historical replay](historical.py)

Run from the repository root with the selected client and the pinned native toolchain.

```sh
python3 -B proof/native-attestation-time/check.py --elf "$NITRO_CLIENT" \
  --qemu "$QEMU_AARCH64" --clang "$CLANG" --lld "$LLD" --z3 "$Z3"
```
