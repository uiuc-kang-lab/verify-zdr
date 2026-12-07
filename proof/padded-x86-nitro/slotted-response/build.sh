#!/usr/bin/env bash
# Build and independently measure a fresh development candidate on the x86 parent.
set -euo pipefail
profile=slotted-response
if [[ ${1:-} == --diagnostic ]]; then
    profile+=/diagnostic
    shift
fi
if (( $# != 3 )); then
    echo "usage: $0 [--diagnostic] NEW_DIRECTORY REFERENCE_EIF MODEL_BF16" >&2
    exit 2
fi
root=$(git rev-parse --show-toplevel)
article="$root/proof/padded-x86-nitro"
out=$(realpath -m "$1")
reference=$(realpath "$2")
model=$(realpath "$3")
image=sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98
mkdir -m 700 "$out"
candidate_python() {
    sudo -n docker run --rm --network none --tmpfs /tmp:rw,exec,size=1g --user "$(id -u):$(id -g)" \
        -v "$root:$root:ro" -v "$out:$out" -v "$reference:/reference.eif:ro" -v "$model:/model.bf16:ro" \
        -w "$root" "$image" python3 -B "$@"
}
candidate_python "$article/$profile/stage.py" "$out/source"
mkdir "$out/output"
sudo -n docker run --rm --network none --tmpfs /tmp:rw,exec,size=1g --user "$(id -u):$(id -g)" \
    -v "$root:$root:ro" -v "$out/source:/build/source:ro" -v "$out/output:/build/output" \
    -e "PROOF_ROOT=$root" -w /build/source "$image" bash -ec '
        source "$PROOF_ROOT/scripts/env.sh"
        export CARGO_TARGET_DIR=/build/output/target CC_x86_64_unknown_linux_musl=cc CARGO_BUILD_JOBS=4 SOURCE_DATE_EPOCH=0
        cargo build --manifest-path tee/Cargo.toml --target x86_64-unknown-linux-musl --locked --offline \
            --release -p confined-nitro --no-default-features --features service --bin nitro-service'
service="$out/output/target/x86_64-unknown-linux-musl/release/nitro-service"
candidate_python "$article/image.py" /reference.eif "$service" /model.bf16 "$out/service.eif" > "$out/build.json"
sudo -n nitro-cli describe-eif --eif-path "$out/service.eif" > "$out/describe.json"
candidate_python "$article/replay_image.py" "$out/service.eif" "$out/describe.json" "$service" \
    "$out/deployment.json" /model.bf16 > "$out/image-evidence.json"
cmp "$out/image-evidence.json" "$article/$profile/image-evidence.json"
cp "$article/$profile/policy.json" "$out/client-policy.json"
