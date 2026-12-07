# Focused x86-64 streaming gate replay

The replay takes the executable controller block from the checked streaming
article and copies the original ingress, prompt history and gate modules.
It checks those four source names against the full streaming proof receipt.
The pinned x86-64 Verus compiled library, harness and Z3 run under QEMU
user mode. The checker requires strict verification, checks the executable's
ELF machine and compares the complete exhaustive harness output.

This is execution of a separately rebuilt focused x86-64 test binary on an
AArch64 Linux host. The selected x86 client integration, authenticated live
notice delivery, physical Nitro, and deployment timing still require their
own evidence. The focused replay leaves the full application proof receipt
in its original scope.

## Run

Prepare the x86-64 Verus distribution and Rust sysroot, an AMD64 Debian 13
glibc sysroot, an AArch64 `qemu-x86_64` binary and the AArch64 LLVM linker.
The Linux host must permit private user and mount namespaces with a
namespaced binfmt_misc mount. The checker registers its emulator within
those namespaces and uses an owner-only scratch directory.

```sh
python3.11 -B proof/padded-v2-streaming-prompt-controller/x86/check.py \
  --verus-dir "$VERUS_X86" --rust-sysroot "$RUST_X86" \
  --linux-sysroot "$LINUX_X86" --qemu "$QEMU_X86" --lld "$AARCH64_LLD" \
  > "$WORK/x86-replay.json"
cmp "$WORK/x86-replay.json" proof/padded-v2-streaming-prompt-controller/x86/evidence.json
```

The AArch64 linker was `rust-lld` from Rust 1.100.0. It is usually under
the AArch64 Rust compiler's sysroot at
`lib/rustlib/aarch64-unknown-linux-gnu/bin/rust-lld`.
The receipt records the selected tool files and staged source digests.
It compares the strict results and complete runtime output across scratch
directories. The test binary's build metadata can depend on its path.

## Prepare the recorded tools

Fetch the [x86-64 Linux Verus release](https://github.com/verus-lang/verus/releases/tag/release/0.2026.11.22.1ce6a59)
and unpack `verus-0.2026.11.22.1ce6a59-x86-linux.zip` into private scratch.
Its SHA-256 is
`c955d5958877f4f907cce80aa996d4239a481984829d82e325938c7bf242b0db`.

Download the `rustc` and `rust-std` tarballs for Rust 1.100.0 and
`x86_64-unknown-linux-gnu` using the official manifest. Extract each and
run its `install.sh --prefix="$RUST_X86" --disable-ldconfig` to populate
only that scratch sysroot. [Rust 1.100.0 distribution manifest](https://static.rust-lang.org/dist/channel-rust-1.100.0.toml)

| Rust archive prefix | SHA-256 of the `.tar.xz` |
| --- | --- |
| `rustc-1.100.0-x86_64-unknown-linux-gnu` | `f1d0b1dec81dab6f523cd098507763487b0d4bd7fd2c87582f154128719be03b` |
| `rust-std-1.100.0-x86_64-unknown-linux-gnu` | `4591b6486594ded52ecd6135db95bf9355bbd3ca7a380888b141528bbcf9a5d4` |

Resolve the Debian filenames through the Trixie ARM64 and AMD64 package
indexes or archive snapshots and check these SHA-256 digests before
extraction. Extract the AMD64 packages into one empty `LINUX_X86` using
`dpkg-deb -x PACKAGE "$LINUX_X86"` or the embedded data tar. Add the
merged-`/usr` links `lib -> usr/lib` and `lib64 -> usr/lib64` in that
scratch sysroot. Extract `usr/bin/qemu-x86_64` from the ARM64 package
into separate scratch. [QEMU user-mode package](https://packages.debian.org/trixie/qemu-user) ·
[Debian package archive](https://deb.debian.org/debian/)

| Debian package | Architecture and version | SHA-256 |
| --- | --- | --- |
| `qemu-user` | ARM64 `1:10.0.13+ds-0+deb13u1` | `c73711af02b97cd5e2667e735d9c06890c57165517110ca4e646c95a7083158d` |
| `libc6` | AMD64 `2.41-12+deb13u5` | `b59b0625cd1a791375d40dab23a4d5d3d0641e3d0a773501becdc3725b7f99cf` |
| `libc6-dev` | AMD64 `2.41-12+deb13u5` | `858f4d477cc39324f3c6582cdebcf38928fb385bb17b40518c77a7dccd296428` |
| `libgcc-s1` | AMD64 `14.2.0-19` | `3c71917b490d1a17aed43196a2787a256ecf060526cdb20216a74bedc061b150` |
| `libgcc-14-dev` | AMD64 `14.2.0-19` | `ca6f2d36d96b19b3eb71405b0b80134d8c89380b02204a2512e5c58ceb090628` |
| `libstdc++6` | AMD64 `14.2.0-19` | `ab1fa05837aa7a92aae748fd07a18a35f7d18bb4a71c4724fe2bbf0e32089de0` |
| `zlib1g` | AMD64 `1:1.3.dfsg+really1.3.1-1+deb13u1` | `8c27c342230503b73dfde629642c3b352e87b554e06d60cf58772f236a305ceb` |

[Focused x86 replay receipt](evidence.json)
