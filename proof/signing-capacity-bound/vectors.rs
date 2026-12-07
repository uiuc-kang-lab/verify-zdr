use std::collections::{BTreeMap,BTreeSet};
use fixture::incremental_signing_monitor::{End, Input, Monitor, Slot, Source};
use fixture::signing_capture::collect;

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
enum Event { Enroll(u8), Verify(u8, bool) }

impl Event {
    fn key(self) -> &'static [u8] {
        match self {
            Event::Enroll(0) | Event::Verify(0, _) => b"key A",
            _ => b"key B",
        }
    }
    fn input(self) -> Input<'static> {
        match self {
            Event::Enroll(_) => Input::Enroll(self.key()),
            Event::Verify(_, actual) => Input::Verify(self.key(), b"message", b"signature", actual),
        }
    }
}

struct Tape<'a> { rows: &'a [Event], emitted: usize }

impl Source<'static> for Tape<'_> {
    fn pull(&mut self, _previous: Option<bool>) -> Option<Input<'static>> {
        let next = self.rows.get(self.emitted).copied()?;
        self.emitted += 1;
        Some(next.input())
    }
}

fn lost(trace: &[Event]) -> bool {
    let mut enrolled = BTreeSet::new();
    let mut alarm = false;
    for event in trace {
        match event {
            Event::Enroll(key) => { enrolled.insert(key); }
            Event::Verify(key, true) if enrolled.contains(key) => { alarm = true; }
            _ => {}
        }
    }
    alarm
}

struct Totals { witnessed: u64, clear: u64, unknown: u64, late: u64, actual: u64 }
impl Totals {
    fn run(&mut self, supplied: &[Event], full: &[Event], weight: u64, slots: usize, fuel: usize) -> (End,usize) {
        let mut descriptors = vec![Slot::empty();slots];
        let mut bytes = [0u8; 128];
        let mut monitor = Monitor::new(&mut descriptors, &mut bytes);
        let mut source = Tape { rows: supplied, emitted: 0 };
        let result = collect(&mut monitor, &mut source, fuel, None);
        let (end, witnessed, _) = result.outcome();
        let length = source.emitted - usize::from(matches!(end, End::Capacity));
        let prefix = &supplied[..length];
        assert_eq!(witnessed, lost(prefix));
        let actual = lost(full);
        self.actual += if actual {weight} else {0};
        if full.starts_with(prefix) && witnessed {
            assert!(actual);
            self.witnessed += weight;
        } else if matches!(end, End::SourceEnd) && prefix == full && !witnessed {
            assert!(!actual);
            self.clear += weight;
        } else {
            self.unknown += weight;
            self.late += if actual {weight} else {0};
        }
        (end,source.emitted)
    }
}

fn main() {
    let enroll = Event::Enroll(0);
    let other = Event::Enroll(1);
    let alarm = Event::Verify(0,true);
    let reject = Event::Verify(0,false);
    let mut mass = Totals {witnessed:0, clear:0, unknown:0, late:0, actual:0};

    let before = [enroll,alarm,other,alarm];
    let (end,emitted) = mass.run(&before,&before,2,1,20);
    assert!(matches!(end, End::Capacity) && emitted == 3);

    let mut suffix = vec![enroll,other];
    suffix.extend([alarm;8]);
    let (end,emitted) = mass.run(&suffix,&suffix,2,1,20);
    assert!(matches!(end, End::Capacity) && emitted == 2);
    let discarded = suffix.len()-emitted;
    assert_eq!(discarded,8);

    let clean = [enroll,reject];
    let (end,_) = mass.run(&clean,&clean,1,4,1);
    assert!(matches!(end, End::Limit));
    let (end,_) = mass.run(&clean,&clean,2,4,20);
    assert!(matches!(end, End::SourceEnd));
    // A genuine EOF from a shorter supplier cannot clear the longer law row.
    let (end,_) = mass.run(&clean[..1],&before,0,4,20);
    assert!(matches!(end, End::SourceEnd));

    assert_eq!((mass.witnessed,mass.unknown,mass.late,mass.clear,mass.actual),(2,3,2,2,4));
    let game_weight = mass.witnessed + mass.unknown + mass.clear;
    // These three complete patterns have different lengths. On this support
    // raw trace equality and ordered equality-pattern identity coincide.
    let source = BTreeMap::from([(&before[..],2u64),(&suffix[..],1u64),(&clean[..],1u64)]);
    let game = BTreeMap::from([(&before[..],2u64),(&suffix[..],2u64),(&clean[..],3u64)]);
    let lower = BTreeMap::from([(&before[..],1u64),(&clean[..],1u64)]);
    let source_weight: u64 = source.values().sum();
    assert_eq!(game.values().sum::<u64>(),game_weight);
    let source_lost: u64 = source.iter().filter(|(t,_)| lost(t)).map(|(_,w)|w).sum();
    let discrepancy: u64 = source.iter().map(|(t,w)| {
        (w*game_weight).saturating_sub(game[t]*source_weight)
    }).sum();
    let credit: u64 = lower.iter().map(|(t,w)| {
        assert!(*w <= source[t]);
        (w*game_weight).min(game[t]*source_weight)
    }).sum();
    let weighted_upper = (mass.witnessed + mass.unknown) * source_weight;
    assert!(mass.actual*source_weight <= weighted_upper);
    assert_eq!((source_weight,game_weight,source_lost,discrepancy,credit),(4,7,3,6,14));
    assert!(source_lost*game_weight <= weighted_upper+discrepancy);
    assert!(source_lost*game_weight+credit <= weighted_upper+source_weight*game_weight);
    println!("{{\"source_weight\":{source_weight},\"game_weight\":{game_weight},\"witnessed\":{},
        \"unresolved\":{},\"unseen_losses\":{},\"clear\":{},\"repeated_discarded_checks\":{discarded},
        \"zero_weight_rows\":1,\"weighted_upper\":{weighted_upper},\"source_alarm_mass\":{source_lost},
        \"scaled_pattern_excess\":{discrepancy},\"partial_overlap_credit\":{credit}}}",
        mass.witnessed,mass.unknown,mass.late,mass.clear);
}
