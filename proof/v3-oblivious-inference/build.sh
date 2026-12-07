#!/usr/bin/env bash
# Static x86 Nitro service and client, built only from staged V3 sources.
set -euo pipefail
root=$(git rev-parse --show-toplevel)
dest=$(realpath -m "$1")
shift
framed_options=()
if [[ $# == 1 && $1 == --direct-framed-recipient ]]; then
    framed_options=(--joined-sender --direct-frame-write)
    set -- --common-refusal-recipient
elif [[ $# == 1 && $1 == --joined-framed-recipient ]]; then
    framed_options=(--joined-sender)
    set -- --common-refusal-recipient
fi
mkdir -m 700 "$dest"
fixed_round=0
fixed_position=0
admitted_ordering=0
uniform_qualification=0
uniform_unpack=0
uniform_exchange=0
uniform_decode=0
case ${1:-} in
    --fixed-round-recipient|--fixed-position-recipient|--admitted-ordering-recipient|--uniform-qualification-recipient|--uniform-unpack-recipient|--uniform-exchange-recipient|--uniform-decode-recipient|--allocation-free-withheld-recipient|--common-refusal-recipient)
        fixed_round=1 ;;
esac
if [[ "$fixed_round" == 1 ]]; then
    packing=()
    if [[ "$1" == --fixed-position-recipient ]]; then
        packing=(--fixed-position-packing)
        fixed_position=1
    fi
    if [[ "$1" == --uniform-decode-recipient || "$1" == --allocation-free-withheld-recipient || "$1" == --common-refusal-recipient ]]; then
        uniform_decode=1
    fi
    if [[ "$1" == --uniform-exchange-recipient || "$uniform_decode" == 1 ]]; then
        uniform_exchange=1
    fi
    if [[ "$1" == --uniform-unpack-recipient || "$uniform_exchange" == 1 ]]; then
        uniform_unpack=1
    fi
    if [[ "$1" == --uniform-qualification-recipient || "$uniform_unpack" == 1 ]]; then
        uniform_qualification=1
    fi
    if [[ "$1" == --admitted-ordering-recipient || "$uniform_qualification" == 1 ]]; then
        packing=(--admitted-ordering)
        fixed_position=1
        admitted_ordering=1
    fi
    [[ $# == 1 ]] || { echo "the fixed-round recipient profile has a fixed stage configuration" >&2; exit 2; }
    python3 -B "$root/proof/v3-oblivious-inference/stage_shared_client.py" "$dest/source" "$dest/genuine" \
        "${packing[@]}" --early-cutoff --verified-canonical-batch --independent-service-poll --public-lifetime-seconds 300 --specialize-worker-initializer
    python3 -B "$root/proof/v3-oblivious-inference/stage_preloaded_recipient.py" "$dest/source"
    if [[ "$uniform_qualification" == 1 ]]; then
        python3 -B "$root/proof/v3-oblivious-inference/stage_refused_records.py" "$dest/source"
    fi
    if [[ "$uniform_unpack" == 1 ]]; then
        python3 -B "$root/proof/v3-oblivious-inference/stage_uniform_unpack.py" "$dest/source"
    fi
    if [[ "$uniform_exchange" == 1 ]]; then
        python3 -B "$root/proof/v3-oblivious-inference/stage_uniform_exchange.py" "$dest/source"
    fi
    if [[ "$uniform_decode" == 1 ]]; then
        python3 -B "$root/proof/v3-oblivious-inference/stage_uniform_decode.py" "$dest/source"
        if [[ "$1" == --allocation-free-withheld-recipient ]]; then
            python3 -B "$root/proof/v3-oblivious-inference/stage_allocation_free_withheld.py" "$dest/source"
        elif [[ "$1" == --common-refusal-recipient ]]; then
            python3 -B "$root/proof/v3-oblivious-inference/stage_common_refusal.py" "$dest/source"
        fi
    fi
else
    python3 -B "$root/proof/v3-oblivious-inference/stage.py" "$dest/source" "$@"
fi
mkdir "$dest/output"
image=sha256:92eabc84e3b51e5aaea3ec0f8886a46b92948e7384009a706c8b370164d12c98
sudo -n docker run --rm --network none --tmpfs /tmp:rw,exec,size=1g --user "$(id -u):$(id -g)" \
    -v "$root:$root:ro" -v "$dest/source:/build/source:ro" -v "$dest/output:/build/output" \
    -e "PROOF_ROOT=$root" -e "FIXED_ROUND_RECIPIENT=$fixed_round" \
    -e "UNIFORM_QUALIFICATION=$uniform_qualification" -e "UNIFORM_EXCHANGE=$uniform_exchange" -e "UNIFORM_DECODE=$uniform_decode" -w /build/source "$image" bash -ec '
        source "$PROOF_ROOT/scripts/env.sh"
        export CARGO_TARGET_DIR=/build/output/target SOURCE_DATE_EPOCH=0 CARGO_BUILD_JOBS=4
        export CC_x86_64_unknown_linux_musl=cc
        cargo build --manifest-path tee/Cargo.toml --locked --offline --release --target x86_64-unknown-linux-musl \
            -p confined-nitro --no-default-features --features service --bin nitro-service
        export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="-C target-feature=+crt-static"
        client=(cargo build --manifest-path tee/Cargo.toml --locked --offline --release --target x86_64-unknown-linux-gnu
                -p confined-nitro --no-default-features --features client)
        if [[ "$FIXED_ROUND_RECIPIENT" == 1 ]]; then
            "${client[@]}" --bin nitro-client --bin mailbox-encode --example verify-public-offer
            if [[ "$UNIFORM_QUALIFICATION" == 1 ]]; then
                cargo test --manifest-path tee/Cargo.toml --locked --offline --release \
                    --target x86_64-unknown-linux-gnu -p confined-nitro --no-default-features \
                    --features client --bin nitro-client response_qualification::tests
            fi
            if [[ "$UNIFORM_EXCHANGE" == 1 ]]; then
                cargo test --manifest-path tee/Cargo.toml --locked --offline --release \
                    --target x86_64-unknown-linux-gnu -p confined-nitro --no-default-features \
                    --features client --bin nitro-client uniform_exchange::tests
            fi
            if [[ "$UNIFORM_DECODE" == 1 ]]; then
                cargo test --manifest-path tee/Cargo.toml --locked --offline --release \
                    --target x86_64-unknown-linux-gnu -p confined-nitro --no-default-features \
                    --features client --bin nitro-client uniform_decode
            fi
            "${client[@]}" --example v3_preloaded_recipient
            cargo build --manifest-path verified-recipient/Cargo.toml --locked --offline --release \
                --target x86_64-unknown-linux-gnu
            (cd "$PROOF_ROOT" && cargo build --locked --offline --release --target x86_64-unknown-linux-gnu \
                --features v3-oblivious --example v3_private_record)
        else
            "${client[@]}" --bin nitro-client
            if [[ -f tee/nitro/examples/simulate_prearmed_notification.rs ]]; then
                "${client[@]}" --example simulate_prearmed_notification
            fi
            "${client[@]}" --example verify-public-offer
        fi'
for path in "$dest/output/target/x86_64-unknown-linux-musl/release/nitro-service" \
            "$dest/output/target/x86_64-unknown-linux-gnu/release/nitro-client"; do
    readelf -h "$path" | rg -q 'Machine:.*X86-64'
    if readelf -lW "$path" | rg 'INTERP' || readelf -dW "$path" | rg 'NEEDED'; then exit 1; fi
    sha256sum "$path"
done
if [[ "$admitted_ordering" == 1 ]]; then
    checker_args=()
    if [[ "$uniform_qualification" == 1 ]]; then
        checker_args=(--uniform-qualification)
        sudo -n docker run --rm --network none --user "$(id -u):$(id -g)" \
            -v "$root:$root:ro" -v "$dest/source/tee/boundary/src:/boundary:ro" -w "$root" "$image" \
            bash -ec 'source scripts/env.sh; cd /tmp; "$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating /boundary/records.rs'
    fi
    if [[ "$uniform_unpack" == 1 ]]; then
        checker_args=(--uniform-unpack)
    fi
    if [[ "$uniform_exchange" == 1 ]]; then
        checker_args=(--uniform-exchange)
    fi
    if [[ "$uniform_decode" == 1 ]]; then
        checker_args=(--uniform-decode)
        if [[ "$1" == --allocation-free-withheld-recipient ]]; then
            checker_args=(--allocation-free-withheld)
        elif [[ "$1" == --common-refusal-recipient ]]; then
            checker_args=(--common-refusal)
        fi
    fi
    sudo -n docker run --rm --network none --user "$(id -u):$(id -g)" \
        -v "$root:$root:ro" -v "$dest/output:/build/output:ro" -w "$root" "$image" \
        python3 -B proof/v3-oblivious-inference/check_admitted_ordering.py /build/output/target "${checker_args[@]}"
elif [[ "$fixed_round" == 1 ]]; then
    python3 -B - "$root/proof/v3-oblivious-inference" "$dest/output/target" "$fixed_position" <<'PY'
import sys
from pathlib import Path

driver, target = map(Path, sys.argv[1:3])
sys.path.insert(0, str(driver))
from addressed_reference import digest_size
from canonical_candidate_profile import FIXED_POSITION_RECIPIENT, FIXED_ROUND_RECIPIENT, MEASURED_IMAGES
import json

profile = FIXED_POSITION_RECIPIENT if sys.argv[3] == "1" else FIXED_ROUND_RECIPIENT
pins = json.loads((driver / MEASURED_IMAGES[profile]).read_bytes())
gnu = target / "x86_64-unknown-linux-gnu/release"
service = target / "x86_64-unknown-linux-musl/release/nitro-service"
for key, path in (("service", service), ("client", gnu/"nitro-client"),
                  ("encoder", gnu/"mailbox-encode"), ("reference", gnu/"examples/v3_private_record"),
                  ("preloaded_reference", gnu/"examples/v3_preloaded_recipient"),
                  ("verified_reference", gnu/"v3-verified-recipient")):
    if digest_size(path) != (pins[key]["sha256"], pins[key]["bytes"]):
        raise ValueError(f"fixed-round recipient build differs for {key}")
PY
fi

if [[ "$uniform_decode" == 1 ]]; then
    "$root/proof/v3-oblivious-inference/build_owner_admission.sh" "$dest/output/target/x86_64-unknown-linux-gnu/release"
fi

if [[ ${1:-} == --common-refusal-recipient ]]; then
    bash "$root/proof/v3-oblivious-inference/build_addressed_exit.sh" "$dest/source" "$dest" --receipt-gate
    python3 -B "$root/proof/v3-oblivious-inference/stage_framed_client.py" "$dest/source" "${framed_options[@]}"
    sudo -n docker run --rm --network none --user "$(id -u):$(id -g)" \
        -v "$root:$root:ro" -v "$dest/source:/build/source:ro" -v "$dest/output:/build/output" \
        -w /build/source -e "PROOF_ROOT=$root" "$image" bash -ec '
            source "$PROOF_ROOT/scripts/env.sh"
            export CARGO_TARGET_DIR=/build/output/target SOURCE_DATE_EPOCH=0 CARGO_BUILD_JOBS=4
            export CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_RUSTFLAGS="-C target-feature=+crt-static"
            export V3_TEST_RECEIPT_GATE=$CARGO_TARGET_DIR/x86_64-unknown-linux-gnu/release/v3-addressed-gate
            args=(--manifest-path tee/Cargo.toml --locked --offline --release --target x86_64-unknown-linux-gnu
                -p confined-nitro --no-default-features --features client --bin nitro-framed-client)
            cargo build "${args[@]}"
            cargo test "${args[@]}" framed_tests'
    python3 -B "$root/proof/v3-oblivious-inference/check_genuine_frame.py" \
        "$dest/output/target/x86_64-unknown-linux-gnu/release/nitro-framed-client" "${framed_options[@]}"
    if [[ " ${framed_options[*]} " == *" --direct-frame-write "* ]]; then
        sudo -n docker run --rm --network none --user "$(id -u):$(id -g)" \
            -v "$root:$root:ro" -v "$dest/output:/build/output:ro" -w "$root" "$image" \
            python3 -B proof/v3-oblivious-inference/check_admitted_ordering.py \
            /build/output/target/x86_64-unknown-linux-gnu/release/nitro-framed-client --direct-framed-client
        python3 -B "$root/proof/v3-oblivious-inference/test_direct_frame_write.py" \
            "$dest/output/target/x86_64-unknown-linux-gnu/release/nitro-framed-client"
    fi
fi
