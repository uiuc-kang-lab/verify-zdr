// Runs at the already-flushed two-client cut. Only the byte/EOF and constant
// NEXT acknowledgments are read; the native observer's future word is absent.
fn offer_observation(tag: u8, value: u64, mark: u8) {
    println!("OBS {tag} {value} {mark}");
    io::stdout().flush().unwrap();
    let mut ack = String::new();
    assert_ne!(io::stdin().read_line(&mut ack).unwrap(), 0);
    assert_eq!(ack.trim(), "NEXT");
}

fn phase(mark: u8) {
    offer_observation(1, PHASE_PC[usize::from(mark)], mark);
}

fn continue_once<'a>(replay: &mut Replay<'a>, storage: &'a Storage) {
    let mut choice = String::new();
    assert_ne!(io::stdin().read_line(&mut choice).unwrap(), 0);
    let release = choice.trim();
    offer_observation(0, 0, 0);
    if release == "EOF" {
        replay.applied(Side::Client, 0, Event::Read(Transfer::Stopped), true);
        replay.applied(Side::Client, 0, Event::Dispatch, false);
        replay.no_receipt(0);
        assert!(replay.audit.borrow().deferred_open.is_none());
        println!("READ_STOP 0");
    } else {
        assert_eq!(release.len(), 2);
        let byte = u8::from_str_radix(release, 16).unwrap();
        let last = storage.continuation.get_or_init(|| [byte]);
        println!("WIRE 0 to {}", hex(last));
        replay.applied(Side::Client, 0, Event::Read(Transfer::Progress(last)), true);
        replay.received[0] += last.len();
        phase(6);
        phase(7);
        replay.applied(Side::Client, 0, Event::Dispatch, true);
        // A genuine completed opening exists now. Defer both its classification
        // and detailed test audit until all three unclassified returns are offered.
        phase(8);
        phase(9);
        phase(10);
        let call = Call {channel:Input::InitiatorReceive,context:0,session:0};
        let accepted = replay.opens.last(call).is_some();
        phase(if accepted { 11 } else { 12 });
        println!("{}", replay.audit.borrow_mut().deferred_open.take().expect("one issued opening"));
        replay.publish_after_open(0);
    }
    replay.snapshot("final");
}
