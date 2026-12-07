// Compiled only into the deterministic, two-context Snow test program.
use snow::HandshakeState;

fn expected(context: usize, field: usize, bytes: &[u8]) {
    let inputs = std::env::var("FV_PUBLIC_FIXTURE_CONTEXTS").unwrap();
    let line = inputs.lines().nth(context).unwrap();
    assert_eq!(line.split_whitespace().nth(field).unwrap(), crate::hex(bytes),
               "fixture context {context} handshake field {field}");
}

pub fn first(context: usize, public: &[u8], binding: &[u8], flight: &[u8]) {
    expected(context, 0, public);
    expected(context, 1, binding);
    expected(context, 2, flight);
}

pub fn second(context: usize, flight: &[u8]) {
    expected(context, 3, flight);
}

pub fn split(context: usize, initiator: bool, state: &mut HandshakeState) {
    let (t1, t2) = state.dangerously_get_raw_split();
    expected(context, 4, &t1);
    expected(context, 5, &t2);
    eprintln!("split {context} {}", if initiator { "client" } else { "service" });
}

pub fn record(context: usize, site: &str, input: &[u8], result: &Option<Vec<u8>>) {
    let output = result.as_deref().map(crate::hex).unwrap_or_else(|| "-".to_owned());
    eprintln!("record {context} {site} {} {output}", crate::hex(input));
}
