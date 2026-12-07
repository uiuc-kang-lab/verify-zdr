# ARM64 client source and proof-stage builds

The release checker compares the selected 5,138,936-byte ARM64 client with three fresh, offline builds of its ordinary command-line entry. The first uses Git revision `984584d05b04b3012ecb52ed03c71751a395fee9`. The second replaces that build’s boundary crate sources with the current sources. The third uses the exact staged sources identified by the attested-client-session receipt. The checker compares the ordinary client, protocol, native verifier, configuration, channel, root certificate, Cargo inputs and vendored source against the original revision before building. [Session proof](../attested-client-session/README.md) · [Selected client and original clean rebuild](../../experiments/arm64-client/README.md)

The three boundary builds have identical typed locals and executable basic blocks in 23 selected optimized Rust MIR functions, including session connection, request, approval, stream transfer and complete-output authorization. The reader’s new local boolean changes its MIR, including the numbering of two basic blocks. A separate probe instantiates both readers and writers on `TcpStream` using the actual production `StreamIo` adapter. The entire resulting AArch64 relocatable object matches across the three builds, including its relocation and symbol tables. Changing the category returned for the reader’s first I/O failure changes its MIR and the object. [MIR selection](mir.py) · [Probe](frames.rs)

The checker reads six complete function ranges in every linked executable. It compares each instruction, resolves every direct B/BL to a function-local offset or a common unambiguous symbol, and compares the typed data at each reconstructed ADRP/ADD address. These operands include the compiled AWS root, platform and PCR literals, eight-byte request ID, four Snow resolver methods, failure text and Rust panic locations. The table records counts of unconditional direct branches, including calls. [Native checker](native.py)

| Selected function | Original address | Bytes | B/BL |
| --- | ---: | ---: | ---: |
| `effects::write_frame` | `0x382964` | 224 | 6 |
| `effects::connect` | `0x382a44` | 5,300 | 99 |
| `effects::request` | `0x383ef8` | 1,184 | 31 |
| `protocol::connect_nitro` | `0x389e48` | 428 | 11 |
| `protocol::request` | `0x389ff4` | 856 | 33 |
| `nitro_client::release_response` | `0x3890a8` | 236 | 7 |

Five ranges agree on every symbolic operand. In `effects::connect`, the diagnostic pathname and column agree at byte offset 3,820. The panic line is 308 in the selected executable and pinned-source build, 383 in the current build and 388 in the proof stage. The ADRP/ADD pair loads this location into X3. The following instructions set X0 to zero, X1 to the slice length and W2 to 48. The BL at offset 3,840 calls `core::slice::index::slice_index_fail` for `&second[..length]`. Under the standard non-returning panic contract and this release's abort profile, this block cannot produce an approved session. The differing line number remains observable on a diagnostic path. All six ranges have identical raw instruction bytes between the fresh pinned and current builds. The linked comparison binds instructions and named call destinations. Execution still depends on the invoked implementations, including indirect calls, and on their memory and platform assumptions. The proof article’s added session wrapper is an executable specification for the ordinary route. The pinned binary enters the original CLI and protocol functions.

The check requires the original Git object, its published client executable, the pinned Rust installation and offline Cargo registry, GNU nm, the Debian Clang 19 and ARM64 musl/UAPI environment documented in the client profile. Use a fresh temporary directory on a filesystem that can execute build scripts, with space for vendored OpenSSL. Build paths affect full ELF digests. The optional hash report records the complete files made by that run. [Build profile](../../experiments/arm64-client/profiles.json) · [Checker](check.py)

```sh
source scripts/env.sh
CARGO_BUILD_JOBS=8 python3 -B proof/client-session-build/check.py \
  --client /path/to/retained/nitro-client --sysroot /path/to/unpacked-musl \
  --clang /path/to/clang-19 --build-hashes /tmp/client-build-hashes.json \
  > /tmp/client-session-build-evidence.json
cmp /tmp/client-session-build-evidence.json proof/client-session-build/evidence.json
```

The cold replay that produced the [checked evidence](evidence.json) recorded the following complete ELF SHA-256 values. Each of the three temporary-path builds differs from the selected ELF.

| Image | Whole ELF SHA-256 |
| --- | --- |
| Selected | `4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38` |
| Fresh pinned revision | `2125bf4457f03b9180a2500b491e90e116d2051723ce47c7a90a9254d2257c56` |
| Fresh current boundary | `f0680185fe771c6548f794f9105ef6abdfec1d851a01663c473e3e19f18553df` |
| Fresh staged boundary | `f998cacd3a998bfa127dd0462a53aad8c5bb216f223132f2557a38f40cb02520` |
