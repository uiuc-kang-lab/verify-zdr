// Reuse the existing erased scheduler and its recorder of actual game calls.
mod existing {
    #![allow(dead_code)]
    include!("application_scheduler_vectors.rs");

    pub(super) fn all_bootstraps() {
        // All four-operation words over five choices, including attempts before
        // an epoch exists, unused/thin capacities and forbidden app traffic.
        for epochs in 0..3 {
            for attempts in 0..4 {
                for word in 0..625 {
                    let mut schedule = word;
                    let mut machine = Machine::new(Recorder(Journal::default()), epochs, attempts);
                    let mut admitted = 0;
                    let mut owners = Vec::new();
                    for _ in 0..4 {
                        let cmd = match schedule % 5 {
                            0 => Command::Epoch, 1 => Command::Attempt(0), 2 => Command::Attempt(1),
                            3 => Command::Attempt(usize::MAX), _ => Command::Ask(Input::InitiatorFinish,0),
                        };
                        schedule /= 5;
                        let expected = match cmd {
                            Command::Epoch if admitted < epochs => {
                                admitted += 1;
                                Action::Enrolled(admitted - 1)
                            }
                            Command::Attempt(ctx) if ctx < admitted && owners.len() < attempts => {
                                owners.push(ctx);
                                Action::Enrolled(owners.len() - 1)
                            }
                            _ => Action::Refused,
                        };
                        assert_eq!(machine.setup(cmd),expected);
                        for id in 0..=epochs {
                            assert_eq!(machine.status(Server,id),if id < admitted {Position::Fresh} else {Position::Absent});
                        }
                        for id in 0..=attempts {
                            assert_eq!(machine.status(Client,id),if id < owners.len() {Position::Fresh} else {Position::Absent});
                        }
                    }
                }
            }
        }
    }

    fn epoch(machine: &mut Machine, ctx: usize) {
        assert_eq!(machine.setup(Command::Epoch),Action::Enrolled(ctx));
        port(machine,Input::Context,ctx);
        port(machine,Input::Prologue,ctx);
        assert!(machine.open_responder(ctx));
    }

    fn attempt(machine: &mut Machine, id: usize, ctx: usize) {
        assert_eq!(machine.setup(Command::Attempt(ctx)),Action::Enrolled(id));
        assert!(matches!(machine.initiate(id),Publication::Started(call,_)
            if call == Call {channel:Input::InitiatorFirst,context:ctx,session:id}));
    }

    pub(super) fn late_enrollment() {
        let seen = Journal::default();
        let mut s = Machine::new(Recorder(seen.clone()),3,4);
        port(&mut s,Input::Start,0);
        epoch(&mut s,0);
        epoch(&mut s,1);
        attempt(&mut s,0,1);
        let first = first_wire(&mut s,0,true);
        first_read(&mut s,1,&first,true);
        let mut reply = write_part(&mut s,Server,1,2);
        // Allocate a new address while the independent server write and old
        // initiator read are in progress. Two clients share epoch 1.
        assert_eq!(s.setup(Command::Attempt(2)),Action::Refused);
        epoch(&mut s,2);
        attempt(&mut s,1,2);
        attempt(&mut s,2,1);
        attempt(&mut s,3,0);
        assert_eq!(s.setup(Command::Epoch),Action::Refused);
        assert_eq!(s.setup(Command::Attempt(1)),Action::Refused);
        reply.extend(drain(&mut s,Server,1,true));
        for (id,ctx) in [(2,1),(3,0),(0,1),(1,2)] {
            if id != 0 { first_wire(&mut s,id,true); }
            // The public game is an inspectable test oracle. Its finish rule
            // accepts an arbitrary submitted second flight. Test addressing
            // even when the scheduler is handed somebody else's bytes.
            body(&mut s,Client,id,&reply);
            applied(&mut s,Client,id,Event::SendLength(17),true);
            let journal = seen.borrow();
            for (row,ch) in [(journal.len()-2,Input::InitiatorFinish),(journal.len()-1,Input::InitiatorSend)] {
                assert_eq!(journal[row].call,Call {channel:ch,context:ctx,session:id});
            }
        }
        let request = drain(&mut s,Client,0,true);
        body(&mut s,Server,1,&request);
        applied(&mut s,Server,1,Event::SendLength(10),true);
        let journal = seen.borrow();
        assert_eq!(journal.len(),10);
        for (row,ch) in [(8,Input::ResponderReceive),(9,Input::ResponderSend)] {
            assert_eq!(journal[row].call,Call {channel:ch,context:1,session:0});
        }
    }

    pub(super) fn existing_routes() { requests(); closed_flushes(); }
}

fn main() {
    existing::all_bootstraps();
    existing::late_enrollment();
    existing::existing_routes();
    println!("7500 bootstrap schedules, 30000 command transitions, four late-interleaved attempts, all five application channels");
}
