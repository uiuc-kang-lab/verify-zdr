use confined_inference::qwen3::*;

#[test]
fn actual_workspace_plan_checks_context_and_exact_budget() {
    for capacity in 1..=CONTEXT {
        let output = capacity / 2;
        let required = (capacity * LAYERS * CACHE_RECORD_WORDS + output) * 4;
        assert!(workspace_plan(capacity, output, required - 1).is_none());
        let plan = workspace_plan(capacity, output, required).unwrap();
        assert_eq!(plan.total_bytes, required);
        assert_eq!(plan.output_start, capacity * LAYERS * CACHE_RECORD_WORDS);
        assert_eq!(plan.total_words - plan.output_start, output);
    }
    assert!(workspace_plan(0, 0, usize::MAX).is_none());
    assert!(workspace_plan(CONTEXT + 1, 0, usize::MAX).is_none());
    assert!(workspace_plan(1, CONTEXT + 1, usize::MAX).is_none());
    assert!(workspace_plan(usize::MAX, usize::MAX, usize::MAX).is_none());
    assert_eq!(workspace_plan(CONTEXT, 0, usize::MAX).unwrap().cache_words, CACHE_WORDS);
}

#[test]
fn cache_layout_boundaries_and_invalid_coordinates() {
    assert_eq!(cache_index(0, 0, 0, 0), Some(0));
    assert_eq!(cache_index(27, 2047, 7, 127), Some(CACHE_ELEMENTS - 1));
    assert_eq!(cache_index(0, 0, 1, 0), Some(128));
    assert_eq!(cache_index(0, 1, 0, 0), Some(1024));
    assert_eq!(cache_index(1, 0, 0, 0), Some(2097152));
    for invalid in [28, usize::MAX] {
        assert_eq!(cache_index(invalid, 0, 0, 0), None);
    }
    assert_eq!(cache_index(0, usize::MAX, 0, 0), None);
    assert_eq!(cache_index(0, 2048, 0, 0), None);
    assert_eq!(cache_index(0, 0, 8, 0), None);
    assert_eq!(cache_index(0, 0, 0, 128), None);
    assert_eq!(cache_index(0, 0, usize::MAX, 0), None);
    assert_eq!(cache_index(0, 0, 0, usize::MAX), None);
}

#[test]
fn checkpoint_parameter_and_memory_accounting() {
    let embeddings = VOCAB * HIDDEN;
    let attention = 2 * HIDDEN * QUERY_HEADS * HEAD_DIM
        + 2 * HIDDEN * KV_HEADS * HEAD_DIM;
    let mlp = 3 * HIDDEN * INTERMEDIATE;
    let norms = 2 * HIDDEN + 2 * HEAD_DIM;
    assert_eq!(PARAMETERS, embeddings + LAYERS * (attention + mlp + norms) + HIDDEN);
    assert_eq!(WEIGHT_BYTES_F32, PARAMETERS * 4);
    assert_eq!(CACHE_ELEMENTS, LAYERS * CONTEXT * KV_HEADS * HEAD_DIM);
    assert_eq!(KV_BYTES_F32, 2 * CACHE_ELEMENTS * 4);
}
