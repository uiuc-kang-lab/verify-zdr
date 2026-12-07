//! Route each adaptive application read to the session retained at its socket ordinal.
use vstd::prelude::*;
use confined_boundary::noise_nk::Primitives;
use crate::{flights::session::lane::Lane, port::{self, Part, Read, Reply}, session_row, workers as w};

verus! {

pub type Event = (Read, Reply);

pub type Observation = (Read, Option<crate::routing::Answer>);

pub open spec fn visible(log: Seq<Event>) -> Seq<Observation> {
    log.map(|_:int, event:Event| (event.0,port::result(event.0,Some(event.1))))
}

pub trait Reader {
    spec fn choice(&self, history: Seq<Observation>) -> Option<Read>;

    fn next(&self, history: &[Event]) -> (out: Option<Read>)
        ensures out == self.choice(visible(history@));
}

pub open spec fn prior<P: Primitives>(workers: w::Workers, rows: w::Rows, i: int) -> w::Views {
    w::views::<P>(workers.take(i), rows.take(i), false)
}

pub open spec fn enrolled<P: Primitives>(lanes: Seq<Lane<P>>, workers: w::Workers, rows: w::Rows) -> bool {
    &&& lanes.len() == workers.len() && lanes.len() == rows.len()
    &&& forall|i:int| 0 <= i < lanes.len() ==> {
        let lane = #[trigger] lanes[i];
        lane.valid() && lane.owner() == i && session_row::aligned(lane, workers[i], prior::<P>(workers,rows,i), rows[i])
    }
}

pub open spec fn attributed<P: Primitives>(event: Event, workers: w::Workers, rows: w::Rows) -> bool {
    let (cmd,reply) = event;
    let i = cmd.socket as int;
    let part = port::result(cmd,Some(reply));
    &&& reply matches Reply::Fragment(key,_) && key == cmd
    &&& part.is_none() ==> reply == Reply::Fragment(cmd,Part::Pending)
    &&& part.is_some() ==> i < workers.len() &&
        port::worker_part(w::view::<P>(workers[i],prior::<P>(workers,rows,i),rows[i],false),cmd,part)
}

pub fn dispatch<P: Primitives>(
    lanes: &mut [Lane<P>], cmd: Read, Ghost(workers): Ghost<w::Workers>, Ghost(rows): Ghost<w::Rows>,
) -> (out: Reply)
    requires enrolled(old(lanes)@,workers,rows),
    ensures enrolled(final(lanes)@,workers,rows), attributed::<P>((cmd,out),workers,rows),
        forall|j:int| 0 <= j < old(lanes).len() && j != cmd.socket ==> #[trigger] final(lanes)@[j] == old(lanes)@[j],
        cmd.socket < old(lanes).len() && old(lanes)@[cmd.socket as int].current(cmd) ==> port::result(cmd,Some(out)).is_some(),
        cmd.socket >= old(lanes).len() ==> final(lanes)@ == old(lanes)@ && out == Reply::Fragment(cmd,Part::Pending),
{
    let i = cmd.socket;
    if i >= lanes.len() { return Reply::Fragment(cmd,Part::Pending); }
    let reply = session_row::step(&mut lanes[i],cmd,Ghost(workers[i as int]),Ghost(prior::<P>(workers,rows,i as int)),Ghost(rows[i as int]));
    reply
}

proof fn roster_slot<P: Primitives>(workers: w::Workers, rows: w::Rows, i: int)
    requires workers.len() == rows.len(), 0 <= i < workers.len(),
    ensures ({
        let views = w::views::<P>(workers,rows,false);
        &&& i < views.len()
        &&& views[i] == w::view::<P>(workers[i],prior::<P>(workers,rows,i),rows[i],false)
    }),
    decreases workers.len(),
{
    if i + 1 == workers.len() {
        assert(workers.take(i) =~= workers.drop_last());
        assert(rows.take(i) =~= rows.drop_last());
        roster_length::<P>(workers.drop_last(),rows.drop_last());
    } else {
        roster_slot::<P>(workers.drop_last(),rows.drop_last(),i);
        assert(workers.drop_last().take(i) =~= workers.take(i));
        assert(rows.drop_last().take(i) =~= rows.take(i));
    }
}

proof fn roster_length<P: Primitives>(workers: w::Workers, rows: w::Rows)
    requires workers.len() == rows.len(),
    ensures w::views::<P>(workers,rows,false).len() == workers.len(),
    decreases workers.len(),
{
    if workers.len()>0 { roster_length::<P>(workers.drop_last(),rows.drop_last()); }
}

pub proof fn supplied<P: Primitives>(event: Event, workers: w::Workers, rows: w::Rows, state: crate::application::State)
    requires workers.len()==rows.len(), state.0==w::views::<P>(workers,rows,false),
        attributed::<P>(event,workers,rows), port::result(event.0,Some(event.1)).is_some(),
    ensures port::supplied_part(state,event.0,port::result(event.0,Some(event.1))),
{
    let i = event.0.socket as int;
    roster_slot::<P>(workers,rows,i);
    port::address_row(state,event.0,port::result(event.0,Some(event.1)),state.0[i]);
}

pub fn run<P: Primitives, A: Reader>(
    lanes: &mut [Lane<P>], reader: &A, limit: usize,
    Ghost(workers): Ghost<w::Workers>, Ghost(rows): Ghost<w::Rows>,
) -> (log: Vec<Event>)
    requires enrolled(old(lanes)@,workers,rows),
    ensures enrolled(final(lanes)@,workers,rows), log.len() <= limit,
        log.len() < limit ==> reader.choice(visible(log@)).is_none(),
        forall|j:int| 0 <= j < log.len() ==> {
            let event = #[trigger] log@[j];
            reader.choice(visible(log@.take(j))) == Some(event.0) && attributed::<P>(event,workers,rows)
        },
        forall|i:int| 0 <= i < old(lanes).len() &&
            (forall|j:int| 0 <= j < log.len() ==> (#[trigger] log@[j]).0.socket != i)
            ==> #[trigger] final(lanes)@[i] == old(lanes)@[i],
{
    let mut log: Vec<Event> = Vec::new();
    while log.len() < limit
        invariant enrolled(lanes@,workers,rows), lanes.len() == old(lanes).len(), log.len() <= limit,
            forall|j:int| 0 <= j < log.len() ==> {
                let event = #[trigger] log@[j];
                reader.choice(visible(log@.take(j))) == Some(event.0) && attributed::<P>(event,workers,rows)
            },
            forall|i:int| 0 <= i < old(lanes).len() &&
                (forall|j:int| 0 <= j < log.len() ==> (#[trigger] log@[j]).0.socket != i)
                ==> #[trigger] lanes@[i] == old(lanes)@[i],
        decreases limit - log.len(),
    {
        let Some(cmd) = reader.next(&log) else { return log; };
        let ghost prefix = log@;
        let ghost before = lanes@;
        let reply = dispatch(lanes,cmd,Ghost(workers),Ghost(rows));
        log.push((cmd,reply));
        proof {
            assert forall|i:int| 0 <= i < old(lanes).len() &&
                (forall|j:int| 0 <= j < log.len() ==> (#[trigger] log@[j]).0.socket != i)
                implies #[trigger] lanes@[i] == old(lanes)@[i] by {
                assert(log@[prefix.len() as int].0 == cmd);
                assert forall|j:int| 0 <= j < prefix.len() implies (#[trigger] prefix[j]).0.socket != i by {
                    assert(prefix[j] == log@[j]);
                }
                assert(before[i] == old(lanes)@[i]);
            }
            assert(log@.take(prefix.len() as int) =~= prefix);
            assert forall|j:int| 0 <= j < prefix.len() implies log@.take(j) =~= prefix.take(j) by {}
        }
    }
    log
}
}
