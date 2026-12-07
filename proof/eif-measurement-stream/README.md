# From a signed enclave image to its PCR inputs

For every accepted ARM64 EIF v4 section layout and every partition of its payload reads, the release verifier feeds the full file to SHA-256. Its CRC input omits exactly the four stored CRC bytes. PCR0 measures the ordered payloads of the kernel, command line and all ramdisks. PCR1 measures the kernel, command line and first ramdisk. PCR2 measures the remaining ramdisks. Each PCR extends the SHA-384 digest of its input from 48 zero bytes. Section headers contribute to file integrity, while metadata and signatures contribute no PCR0–2 payload bytes. The theorem also covers empty reads, empty payloads and partitions made by the customer file parser. [Reader](../../tee/release/eif_measurements.py) · [Checked theorem](stream.rs)

The checker lowers the actual Python dispatch, digest destinations and ramdisk counter to a Verus transition. The induction compares that transition with an independently specified projection over section order. It accounts for the file header, every section header and all payload bytes. The bounded reader performs one digest update per successful read, subtracts the same length and rejects an incomplete section before moving on. The checker inspects the reader, its update paths, and the archive consumer's stream interface. It pins both complete Python files in the receipt. The release selector checks the same pins. [Source correspondence](reader.py) · [Receipt](evidence.json)

The final theorem uses the contracts of ordinary Python file reads and streaming SHA-256, SHA-384 and CRC32. It proves equality of inputs for any deterministic functions with those interfaces. Qualification of an actual deployment also needs approved file identities, a trusted signing key, bootstrap and guest execution assumptions, and live attestation. File extraction and the meaning of the boot command remain separate from the PCR input theorem. [Release validation](../../tee/RELEASE.md)

Run the following from a complete checkout.

```sh
source scripts/env.sh
python3 -B proof/eif-measurement-stream/check.py --check
```

The replay compares every byte passed to each hash and CRC interface on two constructed images at four chunk limits. One exercises the ordinary customer-file parser. The other includes an empty first ramdisk, a signature, metadata and reordered sections. Three altered routing transitions must fail inside Verus. Four source changes must fail the correspondence checks. An injected partial consumer must fail in the real reader at the current section. The repository also has an independent comparison against the pinned AWS reader. [Executable replay](replay.py) · [AWS reference comparison](../../tee/release/check_eif_reference.py)
