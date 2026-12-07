#!/usr/bin/env bash
# Development replay using an already bootstrapped pinned HOL / s2n environment.
set -euo pipefail
here=$(cd -- "$(dirname -- "$0")" && pwd)
: "${HOLDIR:?Set HOLDIR to the built, pinned HOL Light directory}"
: "${S2N:?Set S2N to the pinned s2n-bignum directory}"
export HOLLIGHT_DIR="$HOLDIR" HOLLIGHT_USE_MODULE=1
ulimit -s unlimited
out=$(mktemp -d "${TMPDIR:-/tmp}/zdr-sha-reset.XXXXXX")
echo "Candidate binding, generated proof and logs: $out"
python3 "$here/prepare_reset.py" "${1:?Pass the candidate ELF}" "$out" "${@:2}"
cd "$S2N"
ocaml "$HOLDIR/inline_load.ml" "$out/input.ml" "$out/proof.ml" > "$out/inline.log" 2>&1
"$HOLDIR/hol.sh" compile "$out/proof.ml" -o "$out/proof.cmx" -w -a > "$out/compile.log" 2>&1
"$HOLDIR/hol.sh" link "$out/proof.cmx" -o "$out/proof.native" > "$out/link.log" 2>&1
"$out/proof.native" > "$out/kernel.log" 2>&1
grep -Fx CANDIDATE_SHA256_RESET_KERNEL_OK "$out/kernel.log"
