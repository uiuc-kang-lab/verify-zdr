mod interval;
mod ledger;

use interval::{coverage, Origin, Page, Progress};

fn main() {
    let owner = 17;
    let mut two = 0;
    let mut three = 0;
    let mut early = 0;
    let mut tested = 0;
    for sp in (16384..20480u64).step_by(16) {
        let start = sp - 11016;
        let stop = sp - 2848;
        let first = start / 4096;
        let last = (stop - 1) / 4096;
        if last == first + 1 { two += 1; } else { three += 1; }
        let pages: Vec<_> = (first..=last).map(|page| Page {
            origin: Origin { page, pfn: 0x200 + page, allocation: (page + 7) as usize },
            report: Progress { pfn: 0x200 + page, allocation: (page + 7) as usize,
                owner, exclusive: true, block: 4, completed: 1024 },
        }).collect();
        assert_eq!(coverage(sp,&pages,owner),Some(8168));
        assert_eq!(coverage(sp,&pages[..1],owner),None);
        assert_eq!(coverage(sp,&pages,owner+1),Some(0));
        let index = pages.len()-1;
        let tail = (stop - last*4096) as u16;
        let mut rows=pages.clone();
        rows[index].report.completed=tail/4;
        assert_eq!(coverage(sp,&rows,owner),Some(8168));
        if tail < 4096 { early += 1; }
        rows[index].report.completed-=1;
        assert_eq!(coverage(sp,&rows,owner),Some(8164));
        for i in 0..pages.len() {
            let before = (first+i as u64)*4096;
            let included = stop.min(before+4096)-start.max(before);
            for field in 0..7 {
                let mut lost=pages.clone();
                match field {
                    0 => lost[i].report.exclusive=false,
                    1 => lost[i].report.allocation+=1,
                    2 => lost[i].report.pfn+=1,
                    3 => lost[i].report.owner+=1,
                    4 => lost[i].origin.page+=1,
                    5 => lost[i].report.block=3,
                    _ => lost[i].report.completed=1025,
                }
                assert_eq!(coverage(sp,&lost,owner),Some(8168-included));
                tested+=1;
            }
        }
        // A repeated PFN with the same incarnation certifies separately located
        // original virtual slices. The per-frame observation here is identical.
        let mut alias=pages.clone();
        for p in alias.iter_mut() {
            p.origin.pfn=pages[0].origin.pfn;
            p.origin.allocation=pages[0].origin.allocation;
            p.report=pages[0].report;
        }
        assert_eq!(coverage(sp,&alias,owner),Some(8168));
    }
    assert_eq!(coverage(0,&[],owner),None);
    println!("{two} {three} {early} {tested}");
}
