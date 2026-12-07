# Unsigned padded ARM64 development EIF

The image contains the padded ARM64 service and its deployment manifest, 1,192,099,840 bytes of pinned BF16 weights, the model license, an empty environment, and the command `/service`. Boot uses the archived ARM64 kernel, command line, bootstrap init and NSM module. The bootstrap ramdisk is taken verbatim from the original strict development image assembly.

Two assemblies produced the same 1,213,878,688-byte EIF with SHA-256 `ea227364f57883eb9ff1643767e140c4cb8e6b049844706b4f3caddd42ee3fcc`. PCR1 matches the original bootstrap.

The [receipt](evidence.json) records the complete EIF identity, its three PCRs, the exact file inventory of both ramdisks and the checked identities of all regular files. Nitro CLI independently describes the image. The release verifier then streams the actual EIF, checks the file digest and CRC, requires the unsigned section layout, reproduces the CLI measurements, and checks the embedded file identities against the [candidate deployment manifest](deployment.json), selected build and archived bootstrap. Replacing the expected service with the original development service or supplying a different NSM module digest fails verification.

The selected ARM64 client loaded the development policy derived from these three measurements and rejected two incompatible offers under QEMU. [Client policy and replay](CLIENT.md)

The development image is retained locally at `target/padded-arm64-eif/service.eif`. Packaging this candidate supplies measurements for a future release decision. Production signing, an ARM64 Nitro launch, fresh attestation and a witnessed session are separate steps.

## Reproduce

Use Python 3.11 or newer and Nitro CLI 1.5.3. The first-release artifacts in `target/original-first-release` and the padded ELF in `target/padded-arm64` supply the inputs. Choose a new output filename in an existing directory. The assembler verifies the image before publishing it, and refuses an existing output path.

```sh
python3 proof/padded-arm64-eif/build.py target/padded-arm64-eif/rebuilt.eif
python3 proof/padded-arm64-eif/build.py --check-only target/padded-arm64-eif/service.eif
```

By default the writer shares the existing model file’s extents using Linux FICLONERANGE. Trailing JSON whitespace in the EIF metadata aligns the BF16 payload for this copy. On a different filesystem, pass `--stream-weights` to write the same bytes using ordinary reads and writes. The image metadata uses a fixed build-time placeholder for reproducibility. The Nitro CLI’s raw algorithm label is preserved in the receipt.
