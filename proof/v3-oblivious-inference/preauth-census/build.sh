#!/usr/bin/env bash
# Run from the repository root in the pinned proof image. OPENSSL_PREFIX is
# the install directory from the enrolled origin's completed openssl-sys build.
set -euo pipefail
: "${OPENSSL_PREFIX:?provide the enrolled origin OpenSSL install prefix}"
: "${1:?provide output ELF path}"
lib="$OPENSSL_PREFIX/lib/libcrypto.a"
printf '%s  %s\n' 6102599730a61cfe0a49841bbf5526131fd9a072ee45223b96680468d0230439 "$lib" | sha256sum -c -
gcc -O2 -static -Wall -Wextra -Werror -Wno-deprecated-declarations -I"$OPENSSL_PREFIX/include" \
    proof/v3-oblivious-inference/preauth-census/probe.c "$lib" -o "$1"
