use vstd::prelude::*;
use crate::incremental_signing_monitor as monitor;
use monitor::{End, Monitor, Source};
use crate::receipt_registry_law as registry;

verus! {

/// The fields are private. A returned capture retains an alarm from any
/// earlier admitted prefix, even if a subsequent insertion exhausted storage.
pub struct Capture {
    end: End,
    alarm: bool,
    feedback: Option<bool>,
    retained: Ghost<Seq<registry::Observation<Seq<u8>>>>,
}

impl Capture {
    pub closed spec fn reason(&self) -> End { self.end }
    pub closed spec fn witnessed(&self) -> bool { self.alarm }
    pub closed spec fn prefix(&self) -> Seq<registry::Observation<Seq<u8>>> { self.retained@ }
    pub closed spec fn next_feedback(&self) -> Option<bool> { self.feedback }
    pub open spec fn valid(&self) -> bool {
        self.witnessed() == registry::monitored(self.prefix()).missing
    }
    pub fn outcome(&self) -> (r: (End, bool, Option<bool>))
        ensures r.0 == self.reason(), r.1 == self.witnessed(), r.2 == self.next_feedback(),
    { (self.end, self.alarm, self.feedback) }
}

pub fn collect<'a, S: Source<'a>>(
    monitor: &mut Monitor, source: &mut S, fuel: usize, initial_feedback: Option<bool>,
) -> (out: Capture)
    requires old(monitor).covers(old(source).emitted()),
    ensures out.valid(),
        out.reason() is Capacity ==> final(monitor).stopped()
            && out.prefix() == final(source).emitted().drop_last()
            && out.prefix().len()+1 == final(source).emitted().len(),
        !(out.reason() is Capacity) ==> final(monitor).covers(final(source).emitted())
            && out.prefix() == final(source).emitted(),
        out.reason() is Limit ==> out.prefix().len() == old(source).emitted().len()+fuel,
        old(source).emitted() == out.prefix().take(old(source).emitted().len() as int),
        old(source).emitted().len() <= out.prefix().len() <= old(source).emitted().len()+fuel,
{
    let mut steps = 0usize;
    let mut feedback = initial_feedback;
    let mut alarm = monitor.status().unwrap();
    while steps < fuel
        invariant steps <= fuel, monitor.covers(source.emitted()),
            alarm == registry::monitored(source.emitted()).missing,
            source.emitted().len() == old(source).emitted().len()+steps,
            old(source).emitted() == source.emitted().take(old(source).emitted().len() as int),
        decreases fuel-steps,
    {
        let ghost before = source.emitted();
        let run = monitor::drive(monitor, source, 1, feedback);
        match run.end {
            End::Capacity => {
                proof { assert(source.emitted().drop_last() =~= before); }
                return Capture { end: End::Capacity, alarm, feedback, retained: Ghost(before) };
            }
            End::SourceEnd => {
                proof {
                    assert(source.emitted().take(old(source).emitted().len() as int)
                        =~= before.take(old(source).emitted().len() as int));
                }
                return Capture { end: End::SourceEnd, alarm: run.missing.unwrap(),
                    feedback: run.feedback, retained: Ghost(source.emitted()) };
            }
            End::Limit => {
                proof {
                    assert(source.emitted().take(old(source).emitted().len() as int)
                        =~= before.take(old(source).emitted().len() as int));
                }
                alarm = run.missing.unwrap();
                feedback = run.feedback;
                steps += 1;
            }
        }
    }
    Capture { end: End::Limit, alarm, feedback, retained: Ghost(source.emitted()) }
}
}
