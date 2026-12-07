// Executed with the profile's pinned receipt geometry. PFNs and tickets are model examples.
use crate::ledger::{check, Event, Kind, Row};

fn event(kind: Kind, epoch: u64, frame: u64) -> Event {
    Event {kind, epoch, frame, page: 0, batch: 0, lease: 0, recipient: 0, bytes: 0}
}

pub fn exercise() {
    let args: Vec<String> = std::env::args().collect();
    let epoch: u64 = args[1].parse().unwrap();
    let low: u64 = args[2].parse().unwrap();
    let high: u64 = args[3].parse().unwrap();
    let width: u64 = args[4].parse().unwrap();
    let to = 53;
    let owner = 21;
    let mut positive = 0;
    let mut stopped = 0;
    let mut rejected = 0;
    let mut two = 0;
    let mut three = 0;
    let mut min_edge = u64::MAX;
    for off in (0..width).step_by(16) {
        let sp = 1_048_576 + off;
        let first = (sp-low)/width;
        let last = (sp-high-1)/width;
        let overlap = |p:u64| ((p+1)*width).min(sp-high) - (p*width).max(sp-low);
        min_edge = min_edge.min(overlap(first)).min(overlap(last));
        assert_eq!((first..=last).map(overlap).sum::<u64>(), low - high);
        match last-first+1 { 2 => two += 1, 3 => three += 1, _ => panic!("wrong census") }
        for shape in 0..3 {
            let mut xs = vec![event(Kind::CancelExit,epoch,0)];
            let mut rows = Vec::new();
            for pg in first..=last {
                let id = pg - first;
                let frame = 30 + match shape {0 => id, 1 => id % 2, _ => 0};
                let mut rm = event(Kind::Remove,epoch,frame);
                rm.page = pg;
                rm.batch = pg + 501;
                rows.push(Row{ frame, removed:xs.len(), source:0, last:0, allocation:0, clear:0 });
                xs.push(rm);
            }
            let frames: std::collections::BTreeSet<_> = rows.iter().map(|r| r.frame).collect();
            for frame in frames {
                let source = rows.iter().filter(|r| r.frame==frame).map(|r|r.removed).max().unwrap();
                let last = xs.len();
                xs.push(Event{batch:xs[source].batch,..event(Kind::FinalReference,epoch,frame)});
                let allocation=xs.len();
                xs.push(Event{lease:frame+302,recipient:to,..event(Kind::Allocate,epoch,frame)});
                xs.push(Event{lease:frame+302,recipient:to,..event(Kind::BeginClear,epoch,frame)});
                let clear=xs.len();
                xs.push(Event{lease:frame+302,recipient:to,bytes:width,..event(Kind::ClearReturned,epoch,frame)});
                for r in rows.iter_mut().filter(|r| r.frame==frame) {
                    r.source = source;
                    r.last = last;
                    r.allocation = allocation;
                    r.clear = clear;
                }
            }
            let accepted = |trace:&[Event], cert:&[Row]| check(trace,sp,owner,to,0,epoch,cert);
            assert!(accepted(&xs,&rows));
            positive += 1;
            for n in 0..xs.len() {
                assert!(!accepted(&xs[..n],&rows));
                stopped += 1;
            }
            assert!(!accepted(&xs,&rows[..rows.len()-1]));
            let mut other_page=rows.clone();
            other_page[0]=rows[rows.len()-1];
            assert!(!accepted(&xs,&other_page));
            assert!(!check(&xs,sp,to,to,0,epoch,&rows));
            rejected += 3;
            let pivot=rows[0];
            for (idx,change) in [
                (pivot.clear,Event{bytes:width-1,..xs[pivot.clear]}),
                (pivot.clear,Event{lease:xs[pivot.clear].lease+1,..xs[pivot.clear]}),
                (pivot.clear,Event{kind:Kind::BeginClear,..xs[pivot.clear]}),
                (pivot.clear,Event{frame:pivot.frame+1,..xs[pivot.clear]}),
                (pivot.allocation,Event{recipient:owner,..xs[pivot.allocation]}),
                (pivot.last,Event{batch:xs[pivot.last].batch+1,..xs[pivot.last]}),
                (pivot.last,Event{kind:Kind::SurvivingReference,..xs[pivot.last]}),
                (0,Event{epoch:epoch+1,..xs[0]}),
            ] {
                let mut changed=xs.clone();
                changed[idx]=change;
                assert!(!accepted(&changed,&rows));
                rejected += 1;
            }
            for kind in [Kind::Write,Kind::Allocate,Kind::FinalReference,Kind::OutsideAccess,Kind::Unknown] {
                let mut extended=xs.clone();
                extended.push(event(kind,epoch+1,pivot.frame));
                assert!(!accepted(&extended,&rows));
                rejected += 1;
            }
            // A nonlast result consumes the singleton batch, even if a later claim
            // presents a positive report with the same identity.
            let mut consumed=xs.clone();
            let at=pivot.last;
            consumed.insert(at,Event {kind:Kind::SurvivingReference,..xs[at]});
            let mut moved=rows.clone();
            let shift=|i| if i>=at {i+1} else {i};
            for r in &mut moved {
                r.last=shift(r.last); r.allocation=shift(r.allocation); r.clear=shift(r.clear);
                r.source=shift(r.source); r.removed=shift(r.removed);
            }
            assert!(!accepted(&consumed,&moved));
            rejected+=1;
            let mut conflict = xs.clone();
            conflict.push(Event{frame:150,..xs[pivot.removed]});
            assert!(!accepted(&conflict,&rows));
            rejected += 1;
            let mut foreign=xs.clone();
            foreign.push(event(Kind::Write,epoch+1,155));
            assert!(accepted(&foreign,&rows));
        }
    }
    println!("{positive} {stopped} {rejected} {two} {three} {min_edge}");
}
