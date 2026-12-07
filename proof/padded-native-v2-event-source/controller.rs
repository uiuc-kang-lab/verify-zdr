use history::gate::{Decision, Notice, Stimulus};
use history::history::{apply, Action, State};
use history::receipt::{Action as Private, Scheduled, Service};
use std::io::{self, BufRead};

fn main() {
    let mut state = State::new(2);
    for line in io::stdin().lock().lines() {
        let line = line.unwrap();
        let fields: Vec<_> = line.split_ascii_whitespace().collect();
        let [kind, address, bit] = fields.as_slice() else { panic!("invalid replay row") };
        let address: usize = address.parse().unwrap();
        let bit = match *bit { "0" => false, "1" => true, _ => panic!("invalid replay bit") };
        let private = |action| Action::Private(Scheduled { session: address, action });
        let action = match *kind {
            "prompt" => Action::Prompt(Stimulus::Completed(Notice { session: address, accepted: bit })),
            "select" => Action::Prompt(Stimulus::Select(address)),
            "decoded" => private(Private::AuthenticatedDecoded(bit)),
            "receipt" => private(Private::LocalReceipt(bit)),
            "service" => private(Private::ServiceReceipt(if bit { Service::Confirmed } else { Service::Refused })),
            "output" => private(Private::PrivateOutput { recipient_authorized: true, output_completed: bit }),
            _ => panic!("unknown replay action"),
        };
        let out = apply(&mut state, action);
        let request = match out.request {
            Decision::Wait => "-".to_string(),
            Decision::Request(session, accepted) => format!("{session}:{}", u8::from(accepted)),
        };
        println!("{request} {} {}", u8::from(out.private.completion.is_some()), u8::from(out.private.delivery));
    }
}
