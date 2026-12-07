#!/usr/bin/env bash
# Verify the complete inference crate from the opt-in canonical client source.
set -euo pipefail
usage() {
    echo "Usage: ${0##*/} [--application] [--preloaded-recipient] [--fixed-position-packing] [--admitted-ordering] [--uniform-unpack-recipient] [--uniform-exchange-recipient] [--uniform-decode-recipient] [--allocation-free-withheld-recipient] [--common-refusal-recipient] [--relay-packet]"
    echo "  --preloaded-recipient  Stage the source used by the paired Nitro recipient build."
    echo "  --fixed-position-packing  Verify the 261-position packer and its literal-continuation control."
    echo "  --admitted-ordering  Verify canonical ordering and UTF-8 emission with proven capacity bounds."
    echo "  --uniform-unpack-recipient  Verify the opt-in unpack candidate, including its addressed application."
    echo "  --uniform-exchange-recipient  Verify fixed encrypted requests on refused input and their publication gate."
    echo "  --uniform-decode-recipient  Verify the genuine post-cutoff decoder and its output authorization."
    echo "  --allocation-free-withheld-recipient  Bind the same application proof to the zero-sized checkpoint error."
    echo "  --relay-packet  Verify the common-refusal application with both attested handshakes and the joined instruction count."
    echo "  --common-refusal-recipient  Verify the single post-decode release decision."
    echo "  --application  Also verify the staged boundary and addressed application, including mutation controls."
}
application=false
stage_args=(--verified-canonical-batch)
shared=false
preloaded=false
uniform_unpack=false
uniform_exchange=false
uniform_decode=false
allocation_free_withheld=false
common_refusal=false
relay_packet=false
while [[ $# -gt 0 ]]; do
    case "$1" in
        --help|-h) usage; exit 0 ;;
        --application) application=true ;;
        --uniform-unpack-recipient) uniform_unpack=true ;;
        --uniform-exchange-recipient) uniform_unpack=true; uniform_exchange=true ;;
        --allocation-free-withheld-recipient) uniform_unpack=true; uniform_exchange=true; uniform_decode=true; allocation_free_withheld=true ;;
        --common-refusal-recipient|--relay-packet)
            uniform_unpack=true; uniform_exchange=true; uniform_decode=true; common_refusal=true
            if [[ $1 == --relay-packet ]]; then relay_packet=true; fi ;;
        --uniform-decode-recipient) uniform_unpack=true; uniform_exchange=true; uniform_decode=true ;;
        --fixed-position-packing) stage_args+=("$1") ;;
        --admitted-ordering) shared=true; stage_args+=("$1") ;;
        --preloaded-recipient)
            preloaded=true
            stage_args+=(--early-cutoff --independent-service-poll --public-lifetime-seconds 300 --specialize-worker-initializer) ;;
        *) usage >&2; exit 2 ;;
    esac
    shift
done

if [[ $allocation_free_withheld == true && $common_refusal == true ]]; then usage >&2; exit 2; fi
if [[ $uniform_unpack == true ]]; then
    application=true
    if [[ $shared == false ]]; then stage_args+=(--admitted-ordering); shared=true; fi
    if [[ $preloaded == false ]]; then
        stage_args+=(--early-cutoff --independent-service-poll --public-lifetime-seconds 300 --specialize-worker-initializer)
        preloaded=true
    fi
fi

cd "$(dirname "${BASH_SOURCE[0]}")/../.."
if [[ -z "${ZDR_VERUS:-}" ]]; then source scripts/env.sh; fi
export ZDR_VERUS RUST_MIN_STACK=${RUST_MIN_STACK:-67108864}
driver=proof/v3-oblivious-inference
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
python3 -B "$driver/stage_shared_client.py" "$work/source" "$work/genuine" "${stage_args[@]}"
if [[ $uniform_unpack == true ]]; then
    python3 -B "$driver/stage_preloaded_recipient.py" "$work/source"
    python3 -B "$driver/stage_refused_records.py" "$work/source"
    python3 -B "$driver/stage_uniform_unpack.py" "$work/source"
    if [[ $uniform_exchange == true ]]; then python3 -B "$driver/stage_uniform_exchange.py" "$work/source"; fi
    if [[ $uniform_decode == true ]]; then python3 -B "$driver/stage_uniform_decode.py" "$work/source"; fi
    if [[ $common_refusal == true ]]; then python3 -B "$driver/stage_common_refusal.py" "$work/source"; fi
    if [[ $allocation_free_withheld == true ]]; then python3 -B "$driver/stage_allocation_free_withheld.py" "$work/source"; fi
fi
bash scripts/verify-stdlib.sh "$work"
flags=(--edition=2021 --crate-type lib --no-cheating --compile --triggers-mode silent --num-threads 4 --rlimit 30 --out-dir "$work")
inference_args=(--crate-name confined_inference
    --cfg 'feature="decoder"' --cfg 'feature="v3-oblivious"'
    --cfg 'feature="tokenizer"' --cfg 'feature="oblivious-embeddings"'
    --import "tokenizer_std_specs=$work/std.vir" --extern "tokenizer_std_specs=$work/libtokenizer_std_specs.rlib"
    -L "dependency=$work" "$work/source/src/lib.rs")
"$ZDR_VERUS" "${flags[@]}" --export "$work/inference.vir" "${inference_args[@]}"

reject_source_mutation() {
    local file="$work/source/src/$1.rs" original="$work/original-$1.rs" log="$work/rejected-$1.log"
    local module="$2" function="$3" edit="$4" diagnostic="$5" error="${6:-assertion failed}" status=0
    mv "$file" "$original"
    sed "$edit" "$original" > "$file"
    if cmp -s "$file" "$original"; then echo "missing mutation in $file" >&2; exit 1; fi
    "$ZDR_VERUS" --edition=2021 --crate-type lib --triggers-mode silent --rlimit 30 \
        --verify-only-module "$module" \
        --verify-function "$function" "${inference_args[@]}" >"$log" 2>&1 || status=$?
    if [[ "$status" != 1 ]] || ! grep -Fq "error: $error" "$log" ||
            ! grep -Fq "$diagnostic" "$log"; then
        cat "$log" >&2
        exit 1
    fi
    mv "$original" "$file"
}

if grep -q 'pub(crate) fn admitted(' "$work/source/src/ordered_batch.rs"; then
    reject_source_mutation ordered_batch tokenizer::verified_normalization::decomposition_batch::ordered_batch admitted \
        '/^        decompose_from(utf8::decode_utf8(bytes@.take(length as int)), Seq::empty(), 165).is_ok(),$/d' \
        'assert(total.len() <= 165)'
    echo "Rejected canonical ordering without its decomposition capacity precondition"
    reject_source_mutation fixed_normalized_bytes tokenizer::verified_normalization::fixed_normalized_bytes admitted \
        's/let live=i<count;/let live=i<=count;/' 'assert(cp==input[i as int])'
    echo "Rejected emission of a scalar from the first padding slot"
fi

if [[ -f "$work/source/src/canonical_record.rs" ]]; then
    reject_source_mutation canonical_record canonical_record prepare \
        's/let accepted=bounded \& valid/let accepted=valid/' \
        'tokenized==input_model(record@).is_ok()' 'postcondition not satisfied'
    echo "Rejected treating an oversized private record as an admitted empty prompt"
fi

packer="$work/source/src/fixed_record_pack.rs"
if [[ -f "$packer" ]]; then
    # This is a disposable stage. Preserve the good source and verified export.
    mv "$packer" "$work/original-pack.rs"
    sed 's/let emit = active \& (pos >= literal_end);/let emit = active;/' "$work/original-pack.rs" > "$packer"
    if cmp -s "$packer" "$work/original-pack.rs"; then echo "packing mutation site missing" >&2; exit 1; fi
    status=0
    "$ZDR_VERUS" --edition=2021 --crate-type lib --triggers-mode silent --rlimit 30 \
        --verify-only-module tokenizer::verified_normalization::byte_tokenizer::record_segmenter::ordered_pack \
        --multiple-errors 1 --verify-function pack "${inference_args[@]}" >"$work/rejected-pack.log" 2>&1 || status=$?
    if [[ "$status" != 1 ]] || ! grep -q 'error: assertion failed' "$work/rejected-pack.log" ||
            ! grep -Fq 'assert(packed(done,0) =~= next+pending' "$work/rejected-pack.log"; then
        cat "$work/rejected-pack.log" >&2
        exit 1
    fi
    mv "$work/original-pack.rs" "$packer"
    echo "Rejected emission of a continuation byte from a special token"
fi

"$ZDR_VERUS" "${flags[@]}" --crate-name preloaded_request_proof \
    --import "confined_inference=$work/inference.vir" --extern "confined_inference=$work/libconfined_inference.rlib" \
    --import "tokenizer_std_specs=$work/std.vir" --extern "tokenizer_std_specs=$work/libtokenizer_std_specs.rlib" \
    -L "dependency=$work" "$driver/preloaded_request_proof.rs"

if [[ $application == true ]]; then
    if [[ $uniform_unpack == true ]]; then
        python3 -B "$driver/check_uniform_unpack_source.py" "$work/source" "$work"
    else
        "$ZDR_VERUS" "${flags[@]}" --crate-name confined_boundary --export "$work/boundary.vir" \
            "$work/source/tee/boundary/src/lib.rs"
    fi
    app_args=()
    if [[ $relay_packet == true ]]; then app_args+=(--relay-packet); fi
    if [[ $common_refusal == true ]]; then app_args+=(--common-refusal); fi
    if [[ $allocation_free_withheld == true ]]; then app_args+=(--allocation-free-withheld); fi
    if [[ $uniform_decode == true ]]; then app_args+=(--uniform-decode); fi
    if [[ $uniform_exchange == true ]]; then app_args+=(--uniform-exchange); fi
    if [[ $uniform_unpack == true ]]; then app_args+=(--uniform-unpack-source "$work/source"); fi
    if [[ $shared == true && $preloaded == true ]]; then app_args+=(--shared-record); fi
    python3 -B "$driver/check_addressed_delivery.py" "${app_args[@]}" --exports "$work" --transport-boundary --canonical-client
fi
