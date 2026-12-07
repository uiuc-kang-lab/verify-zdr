use confined_inference::{element_count, kernels::{argmax, matvec}, linear_predict, reset, Error};

fn bits(values: &[f32]) -> Vec<u32> {
    values.iter().map(|value| value.to_bits()).collect()
}

fn poison(len: usize, offset: usize) -> Vec<f32> {
    // Include signed zeros and NaNs with distinct payloads. Numeric equality
    // would miss some unwanted writes and cannot compare NaNs at all.
    const PATTERNS: [u32; 8] = [
        0x7fc0_1234, 0xffc0_5678, 0x8000_0000, 0x0000_0000,
        0x7f80_0000, 0xff80_0000, 0x0000_0001, 0x3f80_0000,
    ];
    (0..len).map(|i| f32::from_bits(PATTERNS[(i + offset) % PATTERNS.len()])).collect()
}

#[test]
fn dimensions_handle_zero_and_machine_size_boundaries() {
    assert_eq!(element_count(0, usize::MAX), Ok(0));
    assert_eq!(element_count(usize::MAX, 0), Ok(0));
    assert_eq!(element_count(usize::MAX, 1), Ok(usize::MAX));
    assert_eq!(element_count(1, usize::MAX), Ok(usize::MAX));
    assert_eq!(element_count(usize::MAX, 2), Err(Error::DimensionOverflow));
    assert_eq!(element_count(2, usize::MAX), Err(Error::DimensionOverflow));
    assert_eq!(element_count(usize::MAX / 2, 2), Ok(usize::MAX - 1));
    assert_eq!(element_count(usize::MAX / 2 + 1, 2), Err(Error::DimensionOverflow));
}

#[test]
fn rejected_shapes_preserve_every_output_bit() {
    let cases: &[(&[f32], usize, usize, &[f32], Error)] = &[
        (&[], usize::MAX, 2, &[], Error::DimensionOverflow),
        (&[], 2, usize::MAX, &[], Error::DimensionOverflow),
        (&[1.0, 2.0, 3.0], 2, 2, &[1.0, 2.0], Error::WeightLength),
        (&[1.0, 2.0, 3.0, 4.0, 5.0], 2, 2, &[1.0, 2.0], Error::WeightLength),
        (&[1.0, 2.0, 3.0, 4.0], 2, 2, &[1.0], Error::InputLength),
        (&[1.0, 2.0, 3.0, 4.0], 2, 2, &[1.0, 2.0, 3.0], Error::InputLength),
        // Shape checks also apply when one dimension is zero.
        (&[1.0], 0, 0, &[], Error::WeightLength),
        (&[], 0, 2, &[], Error::InputLength),
    ];
    for &(weights, rows, cols, input, expected) in cases {
        let mut output = poison(16, 0);
        let before = bits(&output);
        assert_eq!(matvec(weights, rows, cols, input, &mut output), Err(expected));
        assert_eq!(bits(&output), before);
    }

    for output_len in 0..4 {
        let mut output = poison(output_len, 0);
        let before = bits(&output);
        assert_eq!(matvec(&[1.0; 12], 4, 3, &[1.0; 3], &mut output), Err(Error::OutputLength));
        assert_eq!(bits(&output), before);
    }
}

#[test]
fn zero_axes_have_defined_results_and_preserve_the_tail() {
    let mut output = poison(8, 0);
    let before = bits(&output);
    assert_eq!(matvec(&[], 0, 3, &[1.0, 2.0, 3.0], &mut output), Ok(0));
    assert_eq!(bits(&output), before);
    assert_eq!(matvec(&[], 0, 0, &[], &mut output), Ok(0));
    assert_eq!(bits(&output), before);
    assert_eq!(matvec(&[], 3, 0, &[], &mut output), Ok(3));
    assert_eq!(bits(&output[..3]), vec![0; 3]);
    assert_eq!(bits(&output[3..]), before[3..]);
}

#[test]
fn rectangular_corpus_matches_reference_and_overwrites_prior_requests() {
    for rows in 0..=6 {
        for cols in 0..=7 {
            let weights: Vec<f32> = (0..rows * cols)
                .map(|i| ((i * 17 % 23) as f32 - 11.0) / 8.0).collect();
            let input: Vec<f32> = (0..cols)
                .map(|i| ((i * 7 % 13) as f32 - 6.0) / 4.0).collect();
            // Computing each column contribution separately gives a clear
            // independent row-major reference while preserving scalar order.
            let expected: Vec<f32> = (0..rows).map(|row| {
                let terms: Vec<f32> = input.iter().enumerate()
                    .map(|(column, x)| weights[row * cols + column] * x).collect();
                terms.iter().fold(0.0, |total, term| total + term)
            }).collect();
            for extra_capacity in 0..=3 {
                let mut first = poison(rows + extra_capacity, 0);
                let mut second = poison(rows + extra_capacity, 3);
                let first_tail = bits(&first[rows..]);
                let second_tail = bits(&second[rows..]);
                assert_eq!(matvec(&weights, rows, cols, &input, &mut first), Ok(rows));
                assert_eq!(matvec(&weights, rows, cols, &input, &mut second), Ok(rows));
                assert_eq!(bits(&first[..rows]), bits(&expected), "shape {rows}x{cols}");
                assert_eq!(bits(&second[..rows]), bits(&expected), "shape {rows}x{cols}");
                assert_eq!(bits(&first[rows..]), first_tail);
                assert_eq!(bits(&second[rows..]), second_tail);
            }
        }
    }
}

#[test]
fn basis_vectors_select_matrix_columns() {
    let weights = [2.0, -3.0, 5.0, 7.0, 11.0, -13.0];
    for column in 0..3 {
        let mut input = [0.0; 3];
        input[column] = 1.0;
        let mut output = [f32::NAN; 2];
        assert_eq!(matvec(&weights, 2, 3, &input, &mut output), Ok(2));
        assert_eq!(output, [weights[column], weights[3 + column]]);
    }
}

#[test]
fn nonfinite_arithmetic_stays_inside_the_output_prefix() {
    let weights = [f32::INFINITY, 1.0, f32::NEG_INFINITY, 1.0, 0.0, 1.0];
    let mut output = poison(10, 0);
    let tail = bits(&output[3..]);
    assert_eq!(matvec(&weights, 3, 2, &[1.0, f32::INFINITY], &mut output), Ok(3));
    assert_eq!(output[0], f32::INFINITY);
    assert!(output[1].is_nan());
    assert_eq!(output[2], f32::INFINITY);
    assert_eq!(bits(&output[3..]), tail);
}

#[test]
fn argmax_matches_numeric_order_for_special_values_and_first_ties() {
    let values = [
        f32::NEG_INFINITY, -f32::MAX, -1.0, -f32::MIN_POSITIVE,
        -f32::from_bits(1), -0.0, 0.0, f32::from_bits(1),
        f32::MIN_POSITIVE, 1.0, f32::MAX, f32::INFINITY,
    ];
    for &a in &values {
        for &b in &values {
            for &c in &values {
                let scores = [a, b, c];
                let maximum = scores.iter().copied().fold(f32::NEG_INFINITY, f32::max);
                let first = scores.iter().position(|&score| score == maximum).unwrap();
                assert_eq!(argmax(&scores), Ok(first), "bits {:?}", bits(&scores));
            }
        }
    }
    assert_eq!(argmax(&[-0.0, 0.0]), Ok(0));
    assert_eq!(argmax(&[0.0, -0.0]), Ok(0));
    assert_eq!(argmax(&[3.0, 4.0, 4.0, 2.0]), Ok(1));
    assert_eq!(argmax(&[]), Err(Error::EmptyScores));
}

#[test]
fn argmax_rejects_nan_in_every_position_even_after_positive_infinity() {
    for payload in [0x7f80_0001, 0x7fc0_0000, 0x7fff_ffff, 0xff80_0001, 0xffc0_1234, 0xffff_ffff] {
        for index in 0..4 {
            let mut scores = [f32::INFINITY, -1.0, 0.0, 1.0];
            scores[index] = f32::from_bits(payload);
            let before = bits(&scores);
            assert_eq!(argmax(&scores), Err(Error::NaNScore));
            assert_eq!(bits(&scores), before);
        }
    }
}

#[test]
fn reset_writes_positive_zero_to_every_cell_including_unused_capacity() {
    for len in 0..=33 {
        let mut workspace = poison(len, 0);
        reset(&mut workspace);
        assert_eq!(bits(&workspace), vec![0; len]);
        reset(&mut workspace);
        assert_eq!(bits(&workspace), vec![0; len]);
    }
}

#[test]
fn prediction_is_independent_of_prior_workspace_and_clears_scores() {
    // Rows have distinct maxima for these requests; the last request checks
    // first-index tie breaking after a previous successful request.
    let weights = [2.0, -1.0, -3.0, 4.0, 1.0, 1.0];
    let requests = [([1.0, 0.0], 0), ([0.0, 1.0], 1), ([1.0, 1.0], 2), ([0.0, 0.0], 0)];
    for prior_state in 0..8 {
        let mut workspace = poison(3, prior_state);
        for (input, expected) in requests {
            assert_eq!(linear_predict(&weights, 3, 2, &input, &mut workspace), Ok(expected));
            assert_eq!(bits(&workspace), vec![0; 3]);
        }
    }
}

#[test]
fn prediction_rejects_short_or_oversized_workspace_and_clears_all_of_it() {
    for len in [0, 1, 2, 4, 5, 16] {
        let mut workspace = poison(len, 0);
        assert_eq!(linear_predict(&[1.0, 2.0, 3.0], 3, 1, &[1.0], &mut workspace), Err(Error::OutputLength));
        assert_eq!(bits(&workspace), vec![0; len]);
    }
}

#[test]
fn prediction_clears_workspace_on_every_inference_error() {
    let cases: &[(&[f32], usize, usize, &[f32], Error)] = &[
        (&[], 2, usize::MAX, &[], Error::DimensionOverflow),
        (&[1.0], 2, 1, &[1.0], Error::WeightLength),
        (&[1.0, 2.0], 2, 1, &[], Error::InputLength),
        (&[f32::NAN, 2.0], 2, 1, &[1.0], Error::NaNScore),
        (&[1.0, 0.0], 2, 1, &[f32::INFINITY], Error::NaNScore),
        (&[], 0, 0, &[], Error::EmptyScores),
    ];
    for &(weights, rows, cols, input, expected) in cases {
        for prior_state in 0..8 {
            let mut workspace = poison(rows, prior_state);
            assert_eq!(linear_predict(weights, rows, cols, input, &mut workspace), Err(expected));
            assert_eq!(bits(&workspace), vec![0; rows]);
        }
    }
}
