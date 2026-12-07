#!/usr/bin/env bash
# No provisioning, debugging, console attachment, or changes to allocator settings.
set -euo pipefail
[[ $# -ge 1 && $# -le 4 ]] || { echo 'usage: run-once.sh ARTIFACT_DIR [MEMORY_MIB=6144] [CPUS=2] [LISTEN=127.0.0.1:8443]' >&2; exit 1; }
out="$(cd -- "$1" && pwd)"
memory="${2:-6144}"
cpus="${3:-2}"
listen="${4:-127.0.0.1:8443}"
[[ "$memory" =~ ^[0-9]+$ && "$cpus" =~ ^[0-9]+$ ]] || exit 1
launch="$(mktemp)"
enclave_id=''
cleanup() {
  if [[ -n "$enclave_id" ]]; then nitro-cli terminate-enclave --enclave-id "$enclave_id" >/dev/null 2>&1 || true; fi
  rm -f -- "$launch"
}
trap cleanup EXIT
trap 'exit 130' INT
trap 'exit 143' TERM
nitro-cli run-enclave --eif-path "$out/service.eif" --memory "$memory" --cpu-count "$cpus" > "$launch"
enclave_id="$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["EnclaveID"])' "$launch")"
cid="$(python3 -c 'import json,sys; print(json.load(open(sys.argv[1]))["EnclaveCID"])' "$launch")"
[[ "$enclave_id" =~ ^i-[a-zA-Z0-9]+-enc[a-zA-Z0-9]+$ && "$cid" =~ ^[0-9]+$ ]] || exit 1
# Parent-side deadline is availability housekeeping, not a privacy enforcement mechanism.
timeout --signal=TERM 1800 "$out/nitro-relay" "$listen" "$cid"
