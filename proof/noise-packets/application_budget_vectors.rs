#[allow(dead_code)]
mod fixture {
    include!("application_scheduler_vectors.rs");
    use application_scheduler::Scheduled;
    use std::collections::BTreeSet;

    fn write_flush<'a>(ops: &mut Vec<Scheduled<'a>>, side: Side, id: usize, len: usize) {
        for n in [4, len] {
            ops.push(Scheduled::Application(side,id,Event::Write(Transfer::Progress(n))));
        }
        ops.push(Scheduled::Application(side,id,Event::Flush(true)));
    }

    fn receive<'a>(ops: &mut Vec<Scheduled<'a>>, side: Side, id: usize, wire: &'a [u8]) {
        for part in [&wire[..4], &wire[4..]] {
            ops.push(Scheduled::Application(side,id,Event::Read(Transfer::Progress(part))));
        }
        for _ in 0..3 { ops.push(Scheduled::Application(side,id,Event::Dispatch)); }
    }

    fn check_log(journal: &Journal) {
        let rows = journal.borrow();
        let mut unique = BTreeSet::new();
        let mut counts = [[0usize; 2]; 2];
        for row in rows.iter() {
            let (side,id) = match row.call.channel {
                Input::InitiatorFinish | Input::InitiatorSend | Input::InitiatorReceive => (0,row.call.session),
                Input::ResponderReceive | Input::ResponderSend => (1,row.call.context),
                _ => panic!("non-application submission"),
            };
            assert!(unique.insert((row.call.channel.port_name(),id)));
            counts[side][id] += 1;
        }
        assert_eq!(rows.len(),10);
        assert_eq!(counts,[[3,3],[2,2]]);
    }

    pub fn full(single: bool) {
        let (mut s, journal) = configured(&[1,0]);
        let first: Vec<_> = (0..2).map(|id| first_wire(&mut s,id,true)).collect();
        for ctx in 0..2 { first_read(&mut s,ctx,&first[1-ctx],true); }
        let second: Vec<_> = (0..2).map(|ctx| drain(&mut s,Server,ctx,true)).collect();
        let request = framed(&[vec![0x31;17], vec![0xd3;16]].concat());
        let response = framed(&[vec![0x52;10], vec![0xd3;16]].concat());
        let receipt = framed(&TestDigest::digest(&response[4..]));
        let mut ops = Vec::new();
        for id in 0..2 { receive(&mut ops,Client,id,&second[1-id]); }
        for id in [1,0] {
            ops.push(Scheduled::Application(Client,id,Event::SendRecord(vec![0x31;17],true)));
            write_flush(&mut ops,Client,id,33);
            receive(&mut ops,Server,1-id,&request);
        }
        for ctx in 0..2 {
            ops.push(Scheduled::Application(Server,ctx,Event::SendRecord(vec![0x52;10],true)));
            write_flush(&mut ops,Server,ctx,26);
            receive(&mut ops,Client,1-ctx,&response);
        }
        for id in 0..2 {
            ops.push(Scheduled::Application(Client,id,Event::ReceiptDecision(true)));
            write_flush(&mut ops,Client,id,32);
            receive(&mut ops,Server,1-id,&receipt);
        }
        // Retry every previous direction on terminal lanes; try enrolling out of capacity.
        for _ in 0..16 {
            ops.push(Scheduled::Setup(Command::Epoch));
            for id in 0..2 {
                for side in [Client,Server] {
                    ops.push(Scheduled::Application(side,id,Event::Dispatch));
                    ops.push(Scheduled::Application(side,id,Event::SendLength(20)));
                }
            }
        }
        if single {
            for op in ops {
                let before = journal.borrow().len();
                s.perform(op);
                assert!(journal.borrow().len() <= before + 1);
            }
        } else { s.replay(ops); }
        for id in 0..2 {
            for side in [Client,Server] { assert_eq!(s.status(side,id),Position::Application(Stage::Done)); }
        }
        check_log(&journal);
    }

    pub fn empty() {
        let seen = Journal::default();
        let mut s = Machine::new(Recorder(seen.clone()),0,usize::MAX);
        s.replay(vec![Scheduled::Setup(Command::Epoch),Scheduled::Setup(Command::Attempt(0)),
            Scheduled::Initiate(0),Scheduled::Open(0),Scheduled::ReadFirst(0,FirstTransfer::Interrupted),
            Scheduled::Respond(0),Scheduled::WriteFirst(0,FirstTransfer::Progress(4)),Scheduled::FirstFlush(0,true),
            Scheduled::Application(Client,0,Event::SendLength(17))]);
        assert!(seen.borrow().is_empty());
    }
}

fn main() {
    fixture::full(true);
    fixture::full(false);
    fixture::empty();
    println!("two saturated 10-call schedules, per-step limit, zero calls with zero epochs");
}
