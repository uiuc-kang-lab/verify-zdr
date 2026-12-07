mod translations;
mod ledger;
mod alias;
mod book;
mod interval;
mod custody;

use custody::{remaining,retain_page};
use interval::{Origin,Page,Progress};
use ledger::{Event,Kind};

fn event(kind:Kind, frame:u64, epoch:u64) -> Event {
    Event{kind,frame,epoch,page:0,batch:0,lease:9,recipient:8,bytes:4096}
}

fn main() {
    let mut windows=0;
    let mut overlap=0;
    let mut stale=0;
    let mut partial=0;
    for sp in (16384..20480u64).step_by(16) {
        let start=sp-11016;
        let stop=sp-2848;
        let first=start/4096;
        let last=(stop-1)/4096;
        for all_shared in [false,true] {
            let pages:Vec<_>=(first..=last).map(|page| {
                let pfn=if all_shared { 73 } else { 73+page-first };
                Page{origin:Origin{page,pfn,allocation:14},report:Progress{
                    pfn,allocation:14,owner:8,exclusive:true,block:4,completed:1024}}
            }).collect();
            let f=pages[0].origin.pfn;
            let width=if all_shared {8168} else {4096 - start%4096};
            for interference in [Kind::Write,Kind::OutsideAccess,Kind::FinalReference,Kind::Allocate] {
                let xs=[event(Kind::CancelExit,19,2),event(Kind::Write,999,7),
                    event(interference,f,22),event(Kind::Allocate,f,48),
                    event(Kind::ClearReturned,f,48),event(Kind::Unknown,399,50)];
                for cut in 0..=xs.len() {
                    let expected=if cut==xs.len() { 0 } else if cut>=3 {8168-width} else {8168};
                    assert_eq!(remaining(&xs,0,cut,sp,&pages,8),Some(expected));
                    windows+=1;
                    if all_shared && cut==3 && expected==0 { overlap+=1; }
                }
                for mid in 0..=xs.len() {
                    let prior:Vec<_>=pages.iter().map(|p| retain_page(&xs,0,mid,*p).unwrap()).collect();
                    assert_eq!(remaining(&xs,mid,xs.len(),sp,&prior,8),Some(0));
                }
                assert_eq!(remaining(&xs,4,3,sp,&pages,8),None);
                assert_eq!(remaining(&xs,0,7,sp,&pages,8),None);
                assert_eq!(remaining(&xs,0,5,sp,&pages,8),Some(8168-width));
                stale+=1;
            }
            let mut earlier=pages.clone();
            let last_idx=earlier.len()-1;
            earlier[last_idx].report.completed=((stop-last*4096)/4-1) as u16;
            let quiet=[event(Kind::CancelExit,555,3),event(Kind::Other,999,14)];
            assert_eq!(remaining(&quiet,0,2,sp,&earlier,8),Some(8164));
            partial+=1;
        }
    }
    println!("{windows} {overlap} {stale} {partial}");
}
