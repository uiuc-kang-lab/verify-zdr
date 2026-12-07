#!/usr/bin/env bash
# Run on the Nitro Linux parent or a trusted Linux build host of the same architecture.
set -euo pipefail
root="$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")/../../.." && pwd)"
cd "$root"
[[ "$(uname -s)" == Linux ]] || { echo 'Build the EIF on Linux.' >&2; exit 1; }
model="${1:?usage: build.sh WEIGHTS.bf16 SIGNING_KEY.pem PINNED_PUBLIC_KEY.pem [TRUSTED_CLIENT]}"
signing_key="${2:?An explicit operator signing key is required}"
verification_key="${3:?An independently pinned public key is required}"
(( $# <= 4 )) || { echo 'Expected at most one trusted client executable.' >&2; exit 1; }
client_args=()
if (( $# == 4 )); then
  [[ -f "$4" && ! -L "$4" ]] || { echo 'Expected a regular trusted client executable.' >&2; exit 1; }
  client_args=(--trusted-client "$4")
fi
case "$(uname -m)" in
  aarch64) target=aarch64-unknown-linux-musl ;;
  x86_64) target=x86_64-unknown-linux-musl ;;
  *) echo 'Unsupported architecture' >&2; exit 1 ;;
esac
source scripts/env.sh
[[ -f .tools/verus-source/source/vstd/Cargo.toml ]] || { echo 'Run scripts/bootstrap.sh first.' >&2; exit 1; }
for tool in docker nitro-cli python3 openssl; do command -v "$tool" >/dev/null; done
rustup target add "$target"
cargo fetch --manifest-path tee/Cargo.toml --locked
out="$root/target/nitro"
mkdir -p "$out"
# One publication transaction owns this output directory. A concurrent builder
# must not replace its image or measurement file between signing stages.
mkdir "$out/.build-lock" || { echo 'Another release build owns target/nitro/.build-lock' >&2; exit 1; }
trap 'rmdir "$out/.build-lock"' EXIT
rm -f "$out/release-receipt.json" "$out/release-receipt.json.sig"
python3 tee/release/gate.py build --target "$target" --model "$model" \
  --output "$out" --signing-key "$signing_key" --verification-key "$verification_key"
python3 tee/nitro/deploy/package.py prepare "$out/bin/nitro-service" "$model" "$out/image" \
  --relay "$out/bin/nitro-relay" --receipt "$out/build-receipt.json" \
  --verification-key "$verification_key"
# Distinct checkouts must also avoid clobbering a globally shared Docker tag.
image_tag="confined-nitro:$(python3 -c 'import hashlib,sys; print(hashlib.sha256(open(sys.argv[1], "rb").read()).hexdigest())' "$out/build-receipt.json")"
docker build --network=none --tag "$image_tag" "$out/image"
nitro-cli build-enclave --docker-uri "$image_tag" --output-file "$out/service.eif" > "$out/measurements.json"
python3 tee/nitro/deploy/package.py policy "$out/image/deployment.json" "$out/measurements.json" "$out/client-policy.json"
python3 tee/release/gate.py finalize --receipt "$out/build-receipt.json" --directory "$out" \
  --signing-key "$signing_key" --verification-key "$verification_key" "${client_args[@]}"
python3 tee/release/gate.py validate-release --directory "$out" --verification-key "$verification_key" "${client_args[@]}"
printf 'Prepared %s\nDistribute client-policy.json through a trusted channel. No enclave was launched.\n' "$out"
