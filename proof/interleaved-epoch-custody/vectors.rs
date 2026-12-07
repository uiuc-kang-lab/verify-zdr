use crate::{guard, ledger, replay};
use guard::{Enrollment,Saved};
use ledger::{Event,Kind,Row};
use replay::{Pin,Submission};

fn event(k:Kind, epoch:u64, frame:u64) -> Event {
    Event{kind:k,epoch,frame,page:0,batch:0,lease:0,recipient:0,bytes:0}
}
fn sample(sp:u64,id:u64,to:u64,frames:&[u64]) -> (Vec<Event>,Vec<Row>) {
    let mut xs=vec![event(Kind::CancelExit,id,0)];
    let mut rows=Vec::new();
    for (j,&f) in frames.iter().enumerate() {
        let page=(sp-11016)/4096 + j as u64;
        rows.push(Row{frame:f,removed:xs.len(),source:0,last:0,allocation:0,clear:0});
        xs.push(Event{page,batch:page+701,..event(Kind::Remove,id,f)});
    }
    for f in frames.iter().copied().collect::<std::collections::BTreeSet<_>>() {
        let source=rows.iter().filter(|r|r.frame==f).map(|r|r.removed).max().unwrap();
        let last=xs.len();
        xs.push(Event{batch:xs[source].batch,..event(Kind::FinalReference,id,f)});
        let allocation=xs.len();
        // Same numerical lease for every owner and successive physical allocation.
        xs.push(Event{lease:7,recipient:to,..event(Kind::Allocate,id,f)});
        xs.push(Event{lease:7,recipient:to,..event(Kind::BeginClear,id,f)});
        let clear=xs.len();
        xs.push(Event{lease:7,recipient:to,bytes:4096,..event(Kind::ClearReturned,id,f)});
        for r in rows.iter_mut().filter(|r|r.frame==f) {
            r.source=source; r.last=last; r.allocation=allocation; r.clear=clear;
        }
    }
    (xs,rows)
}
fn reindex(rs:&[Row],indices:&[usize]) -> Vec<Row> {
    rs.iter().map(|r| Row{frame:r.frame,removed:indices[r.removed],source:indices[r.source],
        last:indices[r.last],allocation:indices[r.allocation],clear:indices[r.clear]}).collect()
}
fn pins(id:u64,frames:&[u64]) -> Vec<Pin> {
    frames.iter().map(|&frame| Pin{epoch:id,frame}).collect()
}
fn initial(frames:&[u64]) -> Vec<Saved> {
    frames.iter().map(|&frame| Saved{frame,generation:None}).collect()
}
struct Record<'a> {id:u64,owner:u64,to:u64,sp:u64,opened:usize,cancel:usize,rs:&'a[Row],saved:&'a[Saved]}
impl<'a> Record<'a> {
    fn enrollment(&self) -> Enrollment<'_> {
        Enrollment{id:self.id,owner:self.owner,sp:self.sp,opened:self.opened,retired:false,saved:self.saved}
    }
    fn sub(&self) -> Submission<'_> {
        Submission{epoch:self.id,owner:self.owner,recipient:self.to,sp:self.sp,cancel:self.cancel,rows:self.rs}
    }
    fn ready(&self, xs:&[Event], ps:&[Pin]) -> bool {
        guard::check(xs,ps,self.enrollment(),self.to,self.cancel,self.rs)
    }
}
pub fn exercise() {
    let args:Vec<_>=std::env::args().collect();
    let id:u64=args[1].parse().unwrap();
    let width:u64=args[2].parse().unwrap();
    let low:u64=args[3].parse().unwrap();
    let high:u64=args[4].parse().unwrap();
    let mut good=0; let mut hold=0; let mut old=0; let mut pair=0; let mut rejected=0;
    for off in (0..width).step_by(16) {
        let sp=1_048_576+off;
        let pages=(sp-high-1)/width-(sp-low)/width+1;
        for duplicates in [false,true] {
            let fa:Vec<_>=(0..pages).map(|i| 31+if duplicates {i%2} else {i}).collect();
            let fb:Vec<_>=(0..pages).map(|i| 61+i).collect();
            let (ax,ar)=sample(sp,id,19,&fa); let (bx,br)=sample(sp,id+1,29,&fb);
            let mut x=Vec::new();let mut ai=Vec::new();let mut bi=Vec::new();
            for i in 0..ax.len().max(bx.len()){
                if i<ax.len(){ai.push(x.len());x.push(ax[i]);}
                if i<bx.len(){bi.push(x.len());x.push(bx[i]);}
            }
            let ar=reindex(&ar,&ai);let br=reindex(&br,&bi);
            let sa=initial(&fa);let sb=initial(&fb);
            let a=Record{id,owner:11,to:19,sp,opened:0,cancel:ai[0],rs:&ar,saved:&sa};
            let b=Record{id:id+1,owner:12,to:29,sp,opened:0,cancel:bi[0],rs:&br,saved:&sb};
            let mut roster=pins(a.id,&fa); roster.extend(pins(b.id,&fb));
            let cut=ai[ai.len()-1]+1;
            assert!(a.ready(&x[..cut],&roster));
            assert!(!b.ready(&x[..cut],&roster));
            assert!(b.ready(&x,&roster));
            good+=2;
            // Each checked row still depends on complete admission of peer epochs,
            // even when their own worker has emitted no cancellation milestone.
            let mut sharing=roster.clone(); sharing.push(Pin{epoch:id+3,frame:fa[0]});
            assert!(ledger::check(&x[..cut],sp,a.owner,a.to,a.cancel,id,&ar));
            assert!(!a.ready(&x[..cut],&sharing)); hold+=1;
            // Reuse the first worker's frames after its admitted grant. The
            // second worker's events remain interleaved on this same tape.
            let opened=x.len();
            let (cx,cr)=sample(sp,id+2,37,&fa);
            let ci:Vec<_>=(opened..opened+cx.len()).collect();
            let cr=reindex(&cr,&ci);x.extend(cx);
            let saved:Vec<_>=ar.iter().map(|r|Saved{frame:r.frame,generation:Some(r.allocation)}).collect();
            let c=Record{id:id+2,owner:a.to,to:37,sp,opened,cancel:ci[0],rs:&cr,saved:&saved};
            let live=pins(c.id,&fa);
            assert!(c.ready(&x,&live));good+=1;
            assert!(replay::checked_successor(&x,cut,a.sub(),c.sub()));pair+=1;
            assert!(!a.ready(&x,&roster));old+=1;
            // Prefixes cannot use the last clear of any future generation.
            for end in opened..x.len() {
                assert!(!c.ready(&x[..end],&live));hold+=1;
            }
            let retired=Enrollment{retired:true,..a.enrollment()};
            assert!(!guard::check(&x[..cut],&roster,retired,a.to,a.cancel,a.rs));
            let wrong=Enrollment{owner:11,..c.enrollment()};
            assert!(!guard::check(&x,&live,wrong,c.to,c.cancel,c.rs));
            assert!(!replay::checked_successor(&x,cut,a.sub(),Submission{owner:11,..c.sub()}));
            let empty_prior=Enrollment{saved:&sa,..c.enrollment()};
            assert!(!guard::check(&x,&live,empty_prior,c.to,c.cancel,c.rs));
            let mut wrong_generations=saved.clone();
            wrong_generations[0].generation=Some(br[0].allocation);
            assert!(!guard::check(&x,&live,Enrollment{saved:&wrong_generations,..c.enrollment()},c.to,c.cancel,c.rs));
            assert!(!replay::checked_successor(&x,cut,a.sub(),Submission{epoch:id,..c.sub()}));
            let mut unknown=x.clone();unknown.push(event(Kind::Unknown,0,0));
            assert!(!c.ready(&unknown,&live));
            rejected+=7;
        }
    }
    println!("{good} {hold} {old} {pair} {rejected}");
}
