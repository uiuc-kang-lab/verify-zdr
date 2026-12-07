// Exercise the real allocator and its two planners with the selected constants.
fn main() {
    let w = Workspace::new().expect("public workspace");
    macro_rules! check {
        ($field:ident, $count:expr, $zero:expr) => {{
            assert_eq!(w.$field.len(), $count);
            assert!(w.$field.iter().all(|item| *item == $zero));
        }}
    }
    check!(cache, 117440512, 0);
    check!(template, 32768, 0);
    check!(scratch, 131072, 0);
    check!(normalized, 131072, 0);
    check!(prompt, 2048, 0);
    check!(generated, 256, 0);
    check!(logits, 151936, 0.0);
}
