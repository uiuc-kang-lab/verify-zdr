"""Run two independent selected handlers against the same scheduled poll returns."""
import check_socket_prediction as prior

EXPECTED = "paired poll histories and addressed records through pre-poll rejection, first, middle and final cancellation, and a stop past the natural return"


def fixture():
    src = prior.fixture()
    # Each previous fixture has one copy for the fixed-bit source and one for the public strategy.
    def both(old, new):
        nonlocal src
        if src.count(old) != 2:
            raise ValueError("different paired fixture site: " + old)
        src = src.replace(old, new)
    both("mut d: Deployment) -> Vec<Vec<u8>> {", "mut d: Deployment) -> Vec<(Vec<bool>,Vec<u8>)> {")
    both("    let cancel = std::cell::Cell::new(false);", """    let stop = std::cell::Cell::new(None);
    let history = std::cell::RefCell::new(Vec::<bool>::new());
    let mut natural = 0usize;""")
    both("|| cancel.get()", """|| {
        let mut polls = history.borrow_mut();
        let cancelled = stop.get() == Some(polls.len());
        polls.push(cancelled);
        cancelled
    }""")
    both("let epochs = (0..4)", "let epochs = (0..7)")
    both("        4,\n        4,\n", "        7,\n        7,\n")
    both("    for i in 0..4 {\n        let nonce =", """    for i in 0..7 {
        history.borrow_mut().clear();
        let nonce =""")
    both("        cancel.set(i == 2);", """        stop.set(match i {
            2 => Some(0), 4 => Some(6), 5 => Some(usize::MAX), 6 => Some(natural-1), _ => None
        });""")
    both("            assert!(sink.borrow().is_empty());\n            continue;", """            assert!(sink.borrow().is_empty());
            assert!(history.borrow().is_empty());
            continue;""")
    both("        private.push(bytes.clone());", """        let seen = history.borrow();
        match i {
            0 => { natural = seen.len(); assert!(natural > 7 && seen.iter().all(|bit| !bit)); }
            1 => assert!(seen.is_empty()),
            5 => assert_eq!(*seen, vec![false;natural]),
            _ => {
                let ordinal = stop.get().unwrap();
                assert_eq!(seen.len(), ordinal+1);
                assert!(seen[..ordinal].iter().all(|bit| !bit) && seen[ordinal]);
            }
        }
        private.push((seen.clone(), bytes.clone()));""")
    both("        assert_eq!(bytes[9], i as u8);\n        if i == 0 {",
         "        assert_eq!(bytes[9], match i { 0|5 => 0, 1 => 1, _ => 2 });\n        if i == 0 || i == 5 {")
    call = "assert_eq!(predicted::selected_model(&weights, &model, d), baseline);"
    return prior.stage.once(src, call, call + '\n    println!("' + EXPECTED + '");')
