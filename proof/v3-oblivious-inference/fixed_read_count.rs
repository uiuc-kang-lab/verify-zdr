//! Four successful polls and reads from a bounded, atomically published pipe.
//! The private read lengths survive only in the addressed transcript.
use vstd::prelude::*;
verus! {
pub const BASE:u64=288;
pub const WITH_COUNT:u64=348;
pub const RETRY_POLL:u64=25;
pub const RETRY_READ:u64=9;
pub const RETRY_IOCTL:u64=9;
pub struct Slot {pub bytes:nat,pub polls:nat,pub reads:nat,pub ioctls:nat}
pub struct Window {pub queued:bool,pub slots:[Slot;4],pub begin:nat,pub end:nat}
pub open spec fn retry(queued:bool,s:Slot)->nat {
    RETRY_POLL as nat*s.polls+RETRY_READ as nat*s.reads+
        if queued {RETRY_IOCTL as nat*s.ioctls} else {0}
}
pub open spec fn valid_slots(w:Window)->bool {
    &&& w.slots[0].bytes<=1 && w.slots[1].bytes<=3
    &&& w.slots[2].bytes<=1024 && w.slots[3].bytes<=1024
    &&& w.queued || (forall|i:int| 0<=i<4 ==> (#[trigger] w.slots@[i]).ioctls==0)
}
pub open spec fn total(w:Window)->nat {
    (if w.queued {WITH_COUNT as nat} else {BASE as nat})+
        retry(w.queued,w.slots[0])+retry(w.queued,w.slots[1])+retry(w.queued,w.slots[2])+retry(w.queued,w.slots[3])
}
pub open spec fn offset(w:Window,x:nat)->nat {if x<total(w) {x} else {total(w)}}
pub open spec fn cost(v:Option<Window>)->nat {
    match v {None=>0,Some(w)=>(offset(w,w.end)-offset(w,w.begin)) as nat}
}
pub proof fn consecutive(w:Window,a:nat,b:nat,c:nat)
    requires a<=b<=c,
    ensures cost(Some(Window{begin:a,end:b,..w}))+cost(Some(Window{begin:b,end:c,..w}))==
            cost(Some(Window{begin:a,end:c,..w})),
{}
pub proof fn same_work(a:Window,b:Window)
    requires valid_slots(a),valid_slots(b),a.queued==b.queued,a.begin==b.begin,a.end==b.end,
        forall|i:int| 0<=i<4 ==> {
            let l=#[trigger] a.slots@[i];let r=b.slots@[i];
            l.polls==r.polls && l.reads==r.reads && l.ioctls==r.ioctls
        },
    ensures cost(Some(a))==cost(Some(b)),
{}
pub open spec fn limit(x:nat,n:nat)->int {if x<n {x as int} else {n as int}}
pub open spec fn physical(bytes:Seq<u8>)->Seq<Seq<u8>> {
    let a=limit(bytes.len(),1);let b=limit(bytes.len(),4);
    seq![bytes.take(a),bytes.subrange(a,b),bytes.skip(b),Seq::empty()]
}
pub proof fn addressed(bytes:Seq<u8>)
    requires bytes.len()<=1024,
    ensures ({
        let p=physical(bytes);
        &&& p.len()==4 && p[0].len()<=1 && p[1].len()<=3 && p[2].len()<=1024 && p[3].len()==0
        &&& p[0]+p[1]+p[2]+p[3]==bytes
        &&& forall|i:int,j:int| 0<=i<j<4 && #[trigger] p[i].len()==0 ==> #[trigger] p[j].len()==0
    }),
{
    let p=physical(bytes);
    assert(p[0]+p[1]+p[2]+p[3] =~= bytes);
    assert forall|i:int,j:int| 0<=i<j<4 && #[trigger] p[i].len()==0 implies #[trigger] p[j].len()==0 by {
        if i==0 {} else if i==1 {} else {}
    }
}
}
