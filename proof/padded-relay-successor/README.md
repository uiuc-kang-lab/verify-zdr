# Native ARM64 relay for the padded successor

The retained `nitro-relay` is a 690,984-byte static ARM64 Linux executable with SHA-256 `119e961aa340f839d66303a82c2fadfd3045f4a99b06589296f601c040dcd164`. It accepts one TCP connection, connects to the specified enclave CID on VSOCK port 5000, and copies bytes in both directions. The executable contains the repository’s ordinary relay source. The selected client and guest implement the padded protocol. [Relay source](../../tee/nitro/src/bin/relay.rs) · [Port definition](../../tee/nitro/src/config.rs) · [Build receipt](build-evidence.json)

## Restore

Use Python 3 with XZ support and a new output file in an existing directory. The restore tool checks the archive and the entire decoded ELF before publishing an executable file. The compressed archive contains 226,712 bytes with SHA-256 `63c27a3f0695e728c9cd68595e8a1fa1fb39fcf737c5c8aad67c9a1c88561362`.

```sh
python3 -B proof/padded-relay-successor/restore.py /tmp/nitro-relay-successor
```

## Rebuild

On native AArch64 Linux, install Rust 1.100.0 with the `aarch64-unknown-linux-musl` target and make the locked Cargo registry available offline. The recipe exports the source trees from commit `279da453aca102b93032d0f8c04a17916428483d` and uses Verus checkout `078b7dde7f484c78bfc7b66a70f28ba171e6d3dd`. It uses the release gate’s service feature set to compile the relay target. It checks the ELF identity, machine architecture, absence of a program interpreter and absence of a dynamic section. The receipt includes the Rust compiler, Cargo and linker hashes. [Build recipe](rebuild.py)

Use a fresh canonical build directory. Two builds with empty targets at this same path reproduced every byte. A separate directory produced 347 differing bytes, all inside the ELF’s unmapped symbol-name table. The canonical path is required to reproduce the complete retained file.

```sh
python3 -B proof/padded-relay-successor/rebuild.py /tmp/fv-relay-successor/first /path/to/verus-source > /tmp/relay-build.json
cmp /tmp/relay-build.json proof/padded-relay-successor/build-evidence.json
```

The operating-system entry point returned status 1 and the diagnostic `nitro-relay: connection failed` when invoked without its required arguments. The retained client also completed the synthetic reference exchange through this native relay to the measured successor enclave. [Hardware session](SESSION.md) · [Session checker](session.py)
