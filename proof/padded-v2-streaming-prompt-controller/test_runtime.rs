use application::controller::Controller;
use application::prompt_gate::{Decision, Gate, Notice};
use application::prompt_history::{Public, Row};
use application::streaming_ingress::Enrollment;

#[derive(Clone, Copy, Debug)]
enum Input {
    Other,
    Notice(usize, bool),
    Select(usize),
}

const INPUTS: [Input; 9] = [
    Input::Other,
    Input::Notice(0, true),
    Input::Notice(0, false),
    Input::Notice(1, true),
    Input::Notice(1, false),
    Input::Notice(usize::MAX, false),
    Input::Select(0),
    Input::Select(1),
    Input::Select(usize::MAX),
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Expected {
    NoNotice,
    Accepted,
    Refused,
    Used,
}

fn expected(prefix: &[Input]) -> Expected {
    let first_notice = prefix.iter().position(|input| matches!(input, Input::Notice(0, _)));
    match first_notice {
        None => Expected::NoNotice,
        Some(i) if prefix[(i + 1)..].iter().any(|input| matches!(input, Input::Select(0))) => Expected::Used,
        Some(i) if matches!(prefix[i], Input::Notice(0, true)) => Expected::Accepted,
        Some(_) => Expected::Refused,
    }
}

fn check_readout(controller: &Controller, prefix: &[Input]) {
    let state = expected(prefix);
    let preview = match state {
        Expected::Accepted => Some((0, true)),
        Expected::Refused => Some((0, false)),
        Expected::NoNotice | Expected::Used => None,
    };
    assert_eq!(decision(controller.preview(0)), preview, "{prefix:?}");
    assert_eq!(decision(controller.preview(1)), None, "{prefix:?}");
    assert_eq!(decision(controller.preview(usize::MAX)), None, "{prefix:?}");
    assert_eq!(decision(controller.preview(0)), preview, "{prefix:?}");
    let observed = match controller.observe() {
        Gate::Processing => Expected::NoNotice,
        Gate::Ready(true) => Expected::Accepted,
        Gate::Ready(false) => Expected::Refused,
        Gate::Decided => Expected::Used,
    };
    assert_eq!(observed, state, "{prefix:?}");
}

fn decision(value: Decision) -> Option<(usize, bool)> {
    match value {
        Decision::Wait => None,
        Decision::Request(session, accepted) => Some((session, accepted)),
    }
}

fn observed(input: Input) -> Row<()> {
    match input {
        Input::Other => Row::Seen(Public::Original(())),
        Input::Notice(session, accepted) => Row::Seen(Public::Prompt(Notice { session, accepted })),
        Input::Select(session) => Row::OwnSelect(session),
    }
}

#[derive(Default)]
struct Counts {
    streams: usize,
    rows: usize,
    prefixes: usize,
    wait: usize,
    accepted: usize,
    refused: usize,
}

fn check_stream(stream: &[Input], counts: &mut Counts) {
    let mut controller = Controller::start();
    counts.streams += 1;
    check_readout(&controller, &[]);
    counts.prefixes += 1;
    for (i, input) in stream.iter().copied().enumerate() {
        let want = match (input, expected(&stream[..i])) {
            (Input::Select(0), Expected::Accepted) => Some((0, true)),
            (Input::Select(0), Expected::Refused) => Some((0, false)),
            _ => None,
        };
        let got = decision(controller.feed(&observed(input)));
        assert_eq!(got, want, "before={:?} input={input:?}", &stream[..i]);
        match got {
            Some((0, true)) => counts.accepted += 1,
            Some((0, false)) => counts.refused += 1,
            _ => counts.wait += 1,
        }
        counts.rows += 1;
        check_readout(&controller, &stream[..(i + 1)]);
        counts.prefixes += 1;
    }
}

fn check_prefixes(stream: &mut Vec<Input>, remaining: usize, counts: &mut Counts) {
    check_stream(stream, counts);
    if remaining > 0 {
        for input in INPUTS {
            stream.push(input);
            check_prefixes(stream, remaining - 1, counts);
            stream.pop().unwrap();
        }
    }
}

#[derive(Clone, Copy, Debug)]
enum Route {
    SameNotice(bool),
    ForeignNotice(bool),
    SameSelect,
    ForeignSelect,
    Stop,
}

const ROUTE_INPUTS: [Route; 7] = [
    Route::SameNotice(true),
    Route::SameNotice(false),
    Route::ForeignNotice(true),
    Route::ForeignNotice(false),
    Route::SameSelect,
    Route::ForeignSelect,
    Route::Stop,
];

fn expected_route(prefix: &[Route], event: Route) -> Option<(usize, bool)> {
    if !matches!(event, Route::SameSelect) || prefix.iter().any(|input| matches!(input, Route::Stop)) {
        return None;
    }
    let (i, accepted) = prefix.iter().enumerate().find_map(|(i, input)| match input {
        Route::SameNotice(bit) => Some((i, *bit)),
        _ => None,
    })?;
    if prefix[(i + 1)..].iter().any(|input| matches!(input, Route::SameSelect)) {
        return None;
    }
    Some((0, accepted))
}

fn check_enrollment(stream: &[Route], address: u64, foreign: u64, counts: &mut Counts) {
    let mut gate = Enrollment::start(address);
    counts.streams += 1;
    for (i, input) in stream.iter().copied().enumerate() {
        let got = match input {
            Route::SameNotice(bit) => { gate.consume(address, bit); None }
            Route::ForeignNotice(bit) => { gate.consume(foreign, bit); None }
            Route::SameSelect => decision(gate.select(address)),
            Route::ForeignSelect => decision(gate.select(foreign)),
            Route::Stop => { gate.stop(); None }
        };
        assert_eq!(got, expected_route(&stream[..i], input), "address={address} prefix={:?} input={input:?}", &stream[..i]);
        counts.rows += 1;
        match got {
            Some((0, true)) => counts.accepted += 1,
            Some((0, false)) => counts.refused += 1,
            _ => counts.wait += 1,
        }
    }
}

fn check_enrollment_prefixes(stream: &mut Vec<Route>, remaining: usize, address: u64, foreign: u64, counts: &mut Counts) {
    check_enrollment(stream, address, foreign, counts);
    if remaining > 0 {
        for input in ROUTE_INPUTS {
            stream.push(input);
            check_enrollment_prefixes(stream, remaining - 1, address, foreign, counts);
            stream.pop().unwrap();
        }
    }
}

fn check_independent_enrollments() {
    let mut first = Enrollment::start(47);
    let mut second = Enrollment::start(u64::MAX);
    first.consume(47, true);
    second.consume(u64::MAX, false);
    assert_eq!(decision(first.select(u64::MAX)), None);
    assert_eq!(decision(second.select(47)), None);
    assert_eq!(decision(second.select(u64::MAX)), Some((0, false)));
    assert_eq!(decision(first.select(47)), Some((0, true)));
    first.stop();
    first.consume(47, true);
    assert_eq!(decision(first.select(47)), None);
    assert_eq!(decision(second.select(u64::MAX)), None);
}

fn main() {
    let mut counts = Counts::default();
    check_prefixes(&mut Vec::new(), 5, &mut counts);
    let lengths = 0..=5;
    assert_eq!(counts.streams, lengths.clone().map(|n| 9usize.pow(n)).sum());
    assert_eq!(counts.rows, lengths.map(|n| n as usize * 9usize.pow(n)).sum());
    assert_eq!(counts.prefixes, counts.rows + counts.streams);
    assert_eq!(counts.wait + counts.accepted + counts.refused, counts.rows);
    assert_eq!((counts.wait, counts.accepted, counts.refused), (312_707, 5_570, 5_570));
    println!(
        "streams={} rows={} prefixes={} preview_calls={} wait={} accepted={} refused={}",
        counts.streams, counts.rows, counts.prefixes, 4 * counts.prefixes,
        counts.wait, counts.accepted, counts.refused,
    );
    let mut route = Counts::default();
    for (selected, foreign) in [(47, 48), (u64::MAX, 0)] {
        check_enrollment_prefixes(&mut Vec::new(), 5, selected, foreign, &mut route);
    }
    check_independent_enrollments();
    let lengths = 0..=5;
    assert_eq!(route.streams, 2 * lengths.clone().map(|n| 7usize.pow(n)).sum::<usize>());
    assert_eq!(route.rows, 2 * lengths.map(|n| n as usize * 7usize.pow(n)).sum::<usize>());
    assert_eq!(route.wait + route.accepted + route.refused, route.rows);
    assert_eq!((route.wait, route.accepted, route.refused), (182_466, 3_540, 3_540));
    println!("enrollment_streams={} rows={} no_request={} accepted={} refused={} interleaved_pair=ok",
        route.streams, route.rows, route.wait, route.accepted, route.refused);
}
