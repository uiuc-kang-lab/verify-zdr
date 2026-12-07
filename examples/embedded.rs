//! Embedded synthetic weights demonstrate the complete request lifecycle.
//! These weights are not trained and this program is not an LLM.
use confined_inference::linear_predict;

static WEIGHTS: [f32; 12] = [
    1.0, 0.0, 0.0, 0.0,
    0.0, 2.0, 0.0, 0.0,
    0.0, 0.0, 3.0, 1.0,
];

fn main() {
    let input = [1.0, 2.0, 3.0, 4.0];
    let mut workspace = [f32::NAN; 3];
    let class = linear_predict(&WEIGHTS, 3, 4, &input, &mut workspace).unwrap();
    assert_eq!(class, 2); // logits were [1, 4, 13]
    assert!(workspace.iter().all(|x| x.to_bits() == 0));
    println!("class={class}; workspace reset");
}
