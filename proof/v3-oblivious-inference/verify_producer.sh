#!/usr/bin/env bash
set -euo pipefail
cd "$(git rev-parse --show-toplevel)"
source scripts/env.sh
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -B proof/v3-oblivious-inference/stage.py "$work/source" "$@"
bash scripts/verify-stdlib.sh "$work"
export RUST_MIN_STACK=67108864
flags=(--edition=2021 --crate-type lib --no-cheating --compile --num-threads 4 --triggers-mode silent --out-dir "$work")
stdlib=(--import "tokenizer_std_specs=$work/std.vir" --extern "tokenizer_std_specs=$work/libtokenizer_std_specs.rlib" -L "dependency=$work")
"$ZDR_VERUS" "${flags[@]}" --crate-name confined_inference --export "$work/inference.vir" \
    --cfg 'feature="decoder"' --cfg 'feature="v3-oblivious"' --cfg 'feature="tokenizer"' \
    --cfg 'feature="oblivious-embeddings"' "${stdlib[@]}" "$work/source/src/lib.rs"
python3 -B proof/v3-oblivious-inference/stage_v3_handler.py "$work/source/tee/boundary/src/issued.rs"
"$ZDR_VERUS" "${flags[@]}" --crate-name confined_boundary --export "$work/boundary.vir" "$work/source/tee/boundary/src/lib.rs"
cat "$work/source/tee/producer/src/v3.rs" proof/v3-oblivious-inference/issued_v3_handler.rs > "$work/issued_v3.rs"
"$ZDR_VERUS" "${flags[@]}" --crate-name v3_producer "${stdlib[@]}" \
    --import "confined_inference=$work/inference.vir" --extern "confined_inference=$work/libconfined_inference.rlib" \
    --import "confined_boundary=$work/boundary.vir" --extern "confined_boundary=$work/libconfined_boundary.rlib" \
    "$work/issued_v3.rs"
"$ZDR_VERUS" --edition=2021 --compile -o "$work/check-public-request" --no-cheating "${stdlib[@]}" \
    --import "confined_inference=$work/inference.vir" --extern "confined_inference=$work/libconfined_inference.rlib" \
    proof/v3-oblivious-inference/prepared_input.rs
PYTHONPATH=proof/v3-oblivious-inference python3 -B -c 'import sys; from mailbox_shadow import public_hello_request; sys.stdout.buffer.write(public_hello_request())' | "$work/check-public-request"
"$ZDR_VERUS" --edition=2021 --compile -o "$work/decomposition-batch-proof" --no-cheating "${stdlib[@]}" \
    --import "confined_inference=$work/inference.vir" --extern "confined_inference=$work/libconfined_inference.rlib" \
    proof/v3-oblivious-inference/decomposition_batch_proof.rs
"$work/decomposition-batch-proof"
"$ZDR_VERUS" "${flags[@]}" "${stdlib[@]}" \
    --import "confined_inference=$work/inference.vir" --extern "confined_inference=$work/libconfined_inference.rlib" \
    proof/v3-oblivious-inference/check_enrolled_decomposition.rs
rustc --edition=2021 -O proof/v3-oblivious-inference/check_decomposition_scan.rs -o "$work/check-decomposition"
"$work/check-decomposition"
bash proof/v3-oblivious-inference/verify_direct_input.sh "$work"
bash proof/v3-oblivious-inference/verify_direct_input.sh "$work" --fixed-utf8
bash proof/v3-oblivious-inference/verify_direct_input.sh "$work" --pad-rejections
bash proof/v3-oblivious-inference/verify_direct_input.sh "$work" --canonical-input
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating "${stdlib[@]}" \
    --import "confined_inference=$work/inference.vir" --extern "confined_inference=$work/libconfined_inference.rlib" \
    proof/v3-oblivious-inference/check_combining_scan.rs
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating "${stdlib[@]}" \
    --import "confined_inference=$work/inference.vir" --extern "confined_inference=$work/libconfined_inference.rlib" \
    proof/v3-oblivious-inference/check_fixed_order.rs
"$ZDR_VERUS" --edition=2021 --compile -C opt-level=2 -o "$work/composition" --no-cheating "${stdlib[@]}" \
    --import "confined_inference=$work/inference.vir" --extern "confined_inference=$work/libconfined_inference.rlib" \
    proof/v3-oblivious-inference/check_fixed_composition.rs
"$work/composition"
"$ZDR_VERUS" --edition=2021 --compile -C opt-level=2 -o "$work/normalized-bytes" --no-cheating "${stdlib[@]}" \
    --import "confined_inference=$work/inference.vir" --extern "confined_inference=$work/libconfined_inference.rlib" \
    proof/v3-oblivious-inference/check_normalized_bytes.rs
"$work/normalized-bytes"
bash proof/v3-oblivious-inference/verify_byte_tokenizer.sh "$work"
bash proof/v3-oblivious-inference/verify_byte_tokenizer.sh "$work" --cache-categories
bash proof/v3-oblivious-inference/verify_byte_tokenizer.sh "$work" --fixed-piece
bash proof/v3-oblivious-inference/verify_byte_tokenizer.sh "$work" --fixed-added
bash proof/v3-oblivious-inference/verify_byte_tokenizer.sh "$work" --added-positions
bash proof/v3-oblivious-inference/verify_byte_tokenizer.sh "$work" --segment-schedule
bash proof/v3-oblivious-inference/verify_byte_tokenizer.sh "$work" --bpe-tables
bash proof/v3-oblivious-inference/verify_byte_tokenizer.sh "$work" --record-bpe
bash proof/v3-oblivious-inference/verify_byte_tokenizer.sh "$work" --fixed-initialization
bash proof/v3-oblivious-inference/verify_byte_tokenizer.sh "$work" --paired-bpe
d=proof/v3-oblivious-inference
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating --compile -C opt-level=3 "${stdlib[@]}" \
    --import "confined_inference=$work/inference.vir" --extern "confined_inference=$work/libconfined_inference.rlib" \
    -o "$work/copy.rlib" "$d/fixed_token_copy.rs"
python3 -B "$d/check_fixed_token_copy.py" "$work/copy.rlib"
bash "$d/verify_record_piece_merges.sh" "$work"
bash proof/v3-oblivious-inference/verify_byte_tokenizer.sh "$work" --piece-budget
bash proof/v3-oblivious-inference/verify_byte_tokenizer.sh "$work" --full-output
bash proof/v3-oblivious-inference/verify_byte_tokenizer.sh "$work" --record-merges
bash proof/v3-oblivious-inference/verify_byte_tokenizer.sh "$work" --ordered-packing
python3 -B "$d/progress_forecast.py"
python3 -B "$d/atomic_probe_forecast.py"
python3 -B "$d/check_notification_receiver.py"
python3 -B "$d/prompt_ticket.py"
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating proof/v3-oblivious-inference/tokenizer_layout.rs
"$ZDR_VERUS" --edition=2021 --crate-type lib --no-cheating proof/v3-oblivious-inference/record_stopped_view.rs
# The executable channel reduction also imports and checks request_cursor.
"$ZDR_VERUS" --edition=2021 --no-cheating --compile --triggers-mode silent \
    --import "confined_boundary=$work/boundary.vir" --extern "confined_boundary=$work/libconfined_boundary.rlib" \
    -o "$work/request-channel" proof/v3-oblivious-inference/check_request_channel.rs
PYTHONPATH=proof/v3-oblivious-inference python3 -B - "$work" <<'PYTHON'
from pathlib import Path
import sys
from replay_session import read_frames
for role in ("genuine", "cover"):
    fixture = Path("proof/v3-oblivious-inference") / f"dispatcher-contiguous-{role}-fixture"
    frames = read_frames((fixture / "public-frames.bin").read_bytes())
    (Path(sys.argv[1]) / role).write_bytes(frames["request"])
    for name in ("response", "receipt"):
        body = frames[name]
        (Path(sys.argv[1]) / f"{role}.{name}").write_bytes(len(body).to_bytes(4,"big") + body)
PYTHON
"$work/request-channel" "$work/genuine" "$work/cover"
# Compile the erased proof source with the ordinary SHA-256 test provider.
vlib="$(dirname "$ZDR_VERUS")"
rustc --edition=2021 --crate-name confined_boundary --crate-type lib --extern "vstd=$vlib/libvstd.rlib" \
    -L "dependency=$vlib" "$work/source/tee/boundary/src/lib.rs" -o "$work/libreceipt_boundary.rlib"
rustc --edition=2021 --extern "confined_boundary=$work/libreceipt_boundary.rlib" \
    --extern "vstd=$vlib/libvstd.rlib" -L "dependency=$vlib" \
    proof/v3-oblivious-inference/check_receipt_projection.rs -o "$work/receipt-projection"
"$work/receipt-projection" "$work/genuine.response" "$work/genuine.receipt" "$work/cover.response" "$work/cover.receipt"
python3 -B proof/v3-oblivious-inference/check_collector_receipt.py
python3 -B proof/v3-oblivious-inference/check_addressed_delivery.py --exports "$work"
