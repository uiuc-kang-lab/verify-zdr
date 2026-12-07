use query_driver::{Address, Input};
use retained_packet_driver::packet_environment::arguments::Arguments;
use retained_packet_driver::retained_fixture::example;

#[derive(Default)]
struct Totals {
    executions: usize,
    outputs: usize,
    received: usize,
    sent: usize,
    initiated: usize,
    closed: usize,
}

fn main() {
    let mut totals = Totals::default();
    for rounds in [0, 1, 2, 3, 4, 5, 7, 8, 9] {
        for open in [false, true] {
            for silent in [false, true] {
                for scripting in [false, true] {
                    for mask in 0..(1usize << rounds) {
                        let bits: Vec<_> = (0..rounds).map(|i| mask & (1 << i) != 0).collect();
                        for flip in [false, true] {
                            let mut expected = vec![Input::Start, Input::Context, Input::Prologue];
                            if open && rounds >= 1 { expected.push(Input::ResponderFlight); }
                            if open && !silent && rounds >= 3 { expected.push(Input::ResponderReceive); }
                            if open && !silent && rounds >= 5 { expected.push(Input::ResponderSend); }
                            let initiator = open && !silent && rounds >= 8 && scripting && bits[7];
                            if initiator { expected.push(Input::InitiatorFirst); }

                            let mut words: Vec<u64> = (0..rounds+7).map(|i| 41+i as u64).collect();
                            words[3] = if silent {9} else {7};
                            let used = words[..expected.len()].to_vec();
                            words.reverse();
                            let unused = words[..words.len()-used.len()].to_vec();
                            let (out, queue, port, remaining) = example(open, scripting, words, &bits, flip);
                            assert_eq!(out, flip ^ initiator);
                            assert_eq!(remaining, unused);
                            assert_eq!(port.words, used);
                            assert_eq!(port.parity(), expected.len() % 2 == 1);
                            assert_eq!(queue.calls.len(), expected.len());
                            assert_eq!(port.log.len(), expected.len());
                            for (i, channel) in expected.iter().enumerate() {
                                let (call,address,args) = &port.log[i];
                                assert_eq!(queue.calls[i], *call);
                                assert_eq!((call.channel,call.context,call.session), (*channel,0,0));
                                match channel {
                                    Input::Start => {
                                        assert_eq!(*address, Address::Root);
                                        assert!(matches!(args,Arguments::Unit));
                                    }
                                    Input::Context => {
                                        assert_eq!(*address, Address::Context(1));
                                        assert!(matches!(args,Arguments::Unit));
                                    }
                                    Input::Prologue => {
                                        assert_eq!(*address, Address::Context(1));
                                        assert!(matches!(args,Arguments::Prologue(x,y,z) if x==&[42] && y==&[43] && z==&[44]));
                                    }
                                    Input::ResponderFlight => {
                                        assert_eq!(*address, Address::Session(1,1));
                                        assert!(matches!(args,Arguments::Peer(k,x) if k==&[0;32] && x==&[42]));
                                    }
                                    Input::ResponderReceive => {
                                        assert_eq!(*address, Address::Message(1,1,1));
                                        assert!(matches!(args,Arguments::Receive(17,x) if x==&[42]));
                                        totals.received += 1;
                                    }
                                    Input::ResponderSend => {
                                        assert_eq!(*address, Address::Message(1,1,1));
                                        assert!(matches!(args,Arguments::Send(x,false,17) if x==&[42]));
                                        totals.sent += 1;
                                    }
                                    Input::InitiatorFirst => {
                                        assert_eq!(*address, Address::Session(1,1));
                                        assert!(matches!(args,Arguments::Unit));
                                        totals.initiated += 1;
                                    }
                                    _=>panic!("unexpected channel"),
                                }
                            }
                            totals.executions += 1;
                            totals.outputs += usize::from(out);
                            totals.closed += usize::from(!open);
                        }
                    }
                }
            }
        }
    }
    assert!(totals.initiated>0 && totals.sent>0 && totals.received>0 && totals.closed>0);
    println!("executions={} accepts={} silent_receives={} protected_sends={} initiator_flights={} closed_bootstraps={}",
             totals.executions,totals.outputs,totals.received,totals.sent,totals.initiated,totals.closed);
}
