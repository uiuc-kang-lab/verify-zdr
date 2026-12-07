#!/usr/bin/env bash
# Installs only under .tools; never changes shell profiles or a global toolchain.
set -euo pipefail
source "$(dirname -- "${BASH_SOURCE[0]}")/env.sh"

verus_version=0.2026.11.22.1ce6a59
vstd_version=0.0.0-2026-11-22-0344
rustup_version=1.29.3
source_sha=9a4b28faa8eec655bb9a90c41381a002300af767f02e2cc11c5b430185724c8f
case "$ZDR_VERUS_PLATFORM" in
    arm64-macos)
        verus_sha=8efd216b6d104bfa4fe946373fe7d260ad0db613c2c71d074744f1c91eda1e4d
        rust_host=aarch64-apple-darwin
        rustup_sha=63752a1919a3a4793173ec70f8f212621a7ce38ba6a246095984482f4de20f9f ;;
    x86-macos)
        verus_sha=9833442c8d402f329a1ea2cff0117e77e04009031260d6c88b8c771df1b69982
        rust_host=x86_64-apple-darwin
        rustup_sha=bc107f1fb0228de7fa32413c89c1b305cea9cd256e94b01150cd054128145429 ;;
    arm64-linux)
        verus_sha=69e059e0256cdfd48ce5f65b72b68dc54ac5c40e2878e07195dd87fb2b582c0e
        rust_host=aarch64-unknown-linux-gnu
        rustup_sha=9f608c142e0e38a78957d0661ba1dfaf0b6fb37184cfaa4b9a0aa57af6184282 ;;
    x86-linux)
        verus_sha=c955d5958877f4f907cce80aa996d4239a481984829d82e325938c7bf242b0db
        rust_host=x86_64-unknown-linux-gnu
        rustup_sha=b1c8cb14e30889e7e2999e6b69e62d9e9b9ffc0f4df8180564d306d9680e6c55 ;;
esac

check_sha() {
    local file="$1" expected="$2" actual
    if command -v sha256sum >/dev/null 2>&1; then
        actual="$(sha256sum "$file")"
    else
        actual="$(shasum -a 256 "$file")"
    fi
    actual="${actual%% *}"
    if [[ "$actual" != "$expected" ]]; then
        printf 'Checksum mismatch: %s\nExpected %s\nObserved %s\n' "$file" "$expected" "$actual" >&2
        exit 1
    fi
}

download_checked() {
    local url="$1" destination="$2" expected="$3"
    if [[ ! -f "$destination" ]]; then
        curl --fail --location --retry 3 --proto '=https' --tlsv1.2 \
            --output "$destination.download" "$url"
        check_sha "$destination.download" "$expected"
        mv "$destination.download" "$destination"
    fi
    check_sha "$destination" "$expected"
}

mkdir -p "$ZDR_ROOT/.tools/verus"
archive="$ZDR_ROOT/.tools/verus/release.zip"
download_checked \
    "https://github.com/verus-lang/verus/releases/download/release/$verus_version/verus-$verus_version-$ZDR_VERUS_PLATFORM.zip" \
    "$archive" "$verus_sha"
if [[ ! -x "$ZDR_VERUS" ]]; then
    unzip -q "$archive" -d "$ZDR_ROOT/.tools/verus"
fi

source_archive="$ZDR_ROOT/.tools/verus/source.tar.gz"
download_checked \
    "https://github.com/verus-lang/verus/archive/refs/tags/release/$verus_version.tar.gz" \
    "$source_archive" "$source_sha"
if [[ ! -f "$ZDR_ROOT/.tools/verus-source/source/vstd/Cargo.toml" ]]; then
    mkdir -p "$ZDR_ROOT/.tools/verus-source"
    tar xzf "$source_archive" -C "$ZDR_ROOT/.tools/verus-source" --strip-components=1
fi
if ! grep -Fq "version = \"$vstd_version\"" "$ZDR_ROOT/.tools/verus-source/source/vstd/Cargo.toml"; then
    printf 'Existing Verus source has the wrong version; move .tools/verus-source aside and retry.\n' >&2
    exit 1
fi

if [[ ! -x "$CARGO_HOME/bin/rustup" ]]; then
    installer="$ZDR_ROOT/.tools/rustup-init"
    download_checked \
        "https://static.rust-lang.org/rustup/archive/$rustup_version/$rust_host/rustup-init" \
        "$installer" "$rustup_sha"
    chmod +x "$installer"
    "$installer" -y --no-modify-path --profile minimal --default-toolchain "$RUSTUP_TOOLCHAIN"
elif ! rustup run "$RUSTUP_TOOLCHAIN" rustc --version >/dev/null 2>&1; then
    rustup toolchain install "$RUSTUP_TOOLCHAIN" --profile minimal
fi

version_output="$("$ZDR_VERUS" --version)"
if [[ "$version_output" != *"Version: $verus_version"* ]]; then
    printf 'Existing verifier has the wrong version:\n%s\n' "$version_output" >&2
    exit 1
fi
printf '%s\n' "$version_output"
if ! cargo fetch --offline --locked --manifest-path "$ZDR_ROOT/Cargo.toml"; then
    cargo fetch --locked --manifest-path "$ZDR_ROOT/Cargo.toml"
fi
printf '\nReady. Run scripts/verify.sh and scripts/test.sh.\n'
