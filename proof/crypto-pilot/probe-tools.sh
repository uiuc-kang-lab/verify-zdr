#!/usr/bin/env bash
# Read-only environment probe; install nothing and distinguish absence from failure.
set -u
printf 'host: '; uname -sm
for crypto_tool in easycrypt opam ocaml nix docker brew; do
    if command -v "$crypto_tool" >/dev/null 2>&1; then
        printf '%s: %s\n' "$crypto_tool" "$(command -v "$crypto_tool")"
    else
        printf '%s: unavailable on PATH\n' "$crypto_tool"
    fi
done
if command -v curl >/dev/null 2>&1; then
    curl --silent --show-error --connect-timeout 10 --max-time 20 -I \
        https://github.com/EasyCrypt/easycrypt/releases/latest
    crypto_probe_status=$?
    printf 'GitHub connectivity exit status: %s\n' "$crypto_probe_status"
fi
