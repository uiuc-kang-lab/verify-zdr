# Padded ARM64 frame sizes and stopped client reads

This check reads the two unsigned, statically linked AArch64 ELFs identified by the padded build receipt. It checks their file sizes, SHA-256 digests and architecture before decoding executable load segments. The ELF inputs during qualification were `/dev/shm/fv-pad-arm/staged/target/aarch64-unknown-linux-musl/release/nitro-client` and `nitro-service` in the same directory. The build receipt also authenticates the inspected request and service source overlays. [Build identities](../padded-arm64/evidence.json) · [Machine-code evidence](evidence.json)

| Decoded path | Result |
| --- | --- |
| Client send at `0x383164`, service send at `0xb0d274` | For all 32-bit cap inputs, the early shape check passes exactly when the cap is 1 through 61,440, scratch is cap+13 for a zero request tag or cap+14 for a nonzero response tag, and wire is scratch+20. Other validation and channel-state checks follow. |
| Client seal at `0x38327c`, service seal at `0xb0d38c` | The call receives the entire scratch buffer and a destination beginning at wire+4. On normal return, the caller clears the scratch buffer and compares the reported count against scratch+16. On mismatch it clears the entire wire and returns false. The matching path writes that count as four big-endian header bytes. |
| Client TCP request at `0x388d6c` | From the two cap fields, the caller allocates request record, scratch and wire at cap+9, +13 and +33. It allocates response wire, scratch and output at response cap+34, +14 and +10. It clears the two nonempty response work buffers before comparing the pending cap to the response cap. |
| Client response read at `0x38933c` | The read receives the allocated wire pointer and response cap+34. A cap mismatch before reading or a false read result leads to `0x389544`. Neither the read call nor the receipt-delivery call occurs among the 108 instructions normally reachable within the caller from there. The cleanup area contains decrement-by-one bytewise zeroing loops for live output and scratch. On a true read result, the straight-line path passes the same wire pointer and width to receipt delivery at `0x38938c`, after two memcpy calls. |

The whole-frame widths are **34–61,473 bytes for requests** and **35–61,474 for responses**. The four-byte header is included in these ranges. The checker translates the decoded cap bias, carry test, comparisons, tag increment, header shifts and byte stores to fixed-width Z3 queries. It checks the selected call targets, registers and control edges directly in the disassembly. The stopped-path enumeration follows every local conditional branch and assumes ordinary control returns from called functions.

The receipt covers the two linked candidates and these machine-code paths. Interpreting the cap as approved depends on the surrounding session protocol. The operating system’s syscall segmentation and timing, effects inside called routines, erasure of other copies, full binary refinement and production release identity require separate evidence. This check neither starts a service nor signs a release.

## Replay

Mount the directory containing the two matching binaries and run the checker from the repository root. The receipt is emitted on standard output. This check requires no binary build.

```sh
PADDED_ELF_DIR=/dev/shm/fv-pad-arm/staged/target/aarch64-unknown-linux-musl/release
sudo docker run --rm -v "$PWD:/work:ro" -v "$PADDED_ELF_DIR:/elf:ro" -w /work \
  sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98 bash -c \
  'source scripts/env.sh && python3 -B proof/padded-arm64-observation/check.py /elf' \
  > /tmp/padded-arm64-observation.json
cmp /tmp/padded-arm64-observation.json proof/padded-arm64-observation/evidence.json
```

Four controls alter decoded instructions in memory. Changing wire overhead from 20 to 19 and moving a header byte to the wrong bit position each produces a satisfiable counterexample. Reversing the short-read branch and changing the output zeroing stride to two each rejects the corresponding machine instruction check. The original ELF files are read-only throughout.
