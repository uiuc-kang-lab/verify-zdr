//! Project one ordered response stream while a measured header or body send is pending.
use super::{Phase,Response,BEFORE_WRITE};
use confined_boundary::{effects::{self,Io},noise_nk::Primitives,offer,stream::Step};
use vstd::prelude::*;

verus! {
#[derive(Clone,Copy,PartialEq,Eq)]
pub enum Writer { Ready, Pending, Finished, Failed }
#[derive(Clone,Copy)]
pub enum Event { Begin, Peer(usize), Returned(Step) }
#[derive(Clone,Copy)]
pub struct Cursor { pub returned:usize, pub seen:usize, pub state:Writer }

pub open spec fn initial()->Cursor { Cursor{returned:0,seen:0,state:Writer::Ready} }
pub open spec fn end(s:Cursor)->usize { if s.returned<4 {4} else {61474} }
pub open spec fn limit(s:Cursor)->usize { if s.state is Pending {end(s)} else {s.returned} }
pub open spec fn minimum(s:Cursor)->usize { if s.seen>s.returned {s.seen} else {s.returned} }
pub open spec fn valid(s:Cursor)->bool {
    s.returned<=61474 && s.seen<=limit(s) &&
    (s.state is Finished <==> s.returned==61474)
}
pub open spec fn advance(s:Cursor,e:Event)->Option<Cursor>{
    match e{
        Event::Begin if s.state is Ready=>Some(Cursor{state:Writer::Pending,..s}),
        Event::Peer(n) if n>0 && s.seen+n<=limit(s)=>Some(Cursor{seen:(s.seen+n) as usize,..s}),
        Event::Returned(r) if s.state is Pending=>match r{
            Step::Progress(n) if s.seen<=s.returned+n<=end(s)=>Some(Cursor{returned:(s.returned+n) as usize,
                state:if n==0{Writer::Failed}else if s.returned+n==61474{Writer::Finished}else{Writer::Ready},..s}),
            Step::Interrupted if s.seen<=s.returned=>Some(Cursor{state:Writer::Ready,..s}),
            Step::Failed if s.seen<=s.returned=>Some(Cursor{state:Writer::Failed,..s}),
            _=>None,
        },
        _=>None,
    }
}
// The kernel can accept additional offered bytes between observations. At a
// native return its cumulative accepted count must equal the returned cursor.
pub open spec fn physical(s:Cursor,queued:usize,e:Event,at:usize,next:Cursor)->bool {
    &&& queued<=at<=limit(s)
    &&& match e{
        Event::Begin=>s.state is Ready && next==Cursor{state:Writer::Pending,..s},
        Event::Peer(n)=>n>0 && s.seen+n<=at && next==Cursor{seen:(s.seen+n) as usize,..s},
        Event::Returned(r)=> s.state is Pending && match r{
            Step::Progress(n)=>at==s.returned+n && next==Cursor{returned:at,
                state:if n==0{Writer::Failed}else if at==61474{Writer::Finished}else{Writer::Ready},..s},
            Step::Interrupted=>at==s.returned && next==Cursor{state:Writer::Ready,..s},
            Step::Failed=>at==s.returned && next==Cursor{state:Writer::Failed,..s},
        },
    }
}
pub proof fn project(s:Cursor,q:usize,e:Event,at:usize,t:Cursor)
    requires valid(s),minimum(s)<=q<=limit(s),physical(s,q,e,at,t),
    ensures advance(s,e)==Some(t),valid(t),minimum(t)<=at<=limit(t),
{match e{Event::Returned(Step::Progress(_))=>{},_=>{}}}

pub proof fn realize(s:Cursor,e:Event,t:Cursor)
    requires valid(s),advance(s,e)==Some(t),
    ensures valid(t),physical(s,minimum(s),e,minimum(t),t),
{match e{Event::Returned(Step::Progress(_))=>{},_=>{}}}

pub open spec fn run(s:Cursor,xs:Seq<Event>)->Option<Cursor> decreases xs.len(){
    if xs.len()==0 {Some(s)} else {match advance(s,xs[0]){
        None=>None,Some(t)=>run(t,xs.skip(1)),
    }}
}
pub type Cut=(usize,Cursor);
pub open spec fn witness(s:Cursor,xs:Seq<Event>)->Seq<Cut> decreases xs.len(){
    if xs.len()==0{seq![]}else{match advance(s,xs[0]){
        None=>seq![],Some(t)=>seq![(minimum(t),t)]+witness(t,xs.skip(1)),
    }}
}
pub open spec fn trace(s:Cursor,q:usize,xs:Seq<Event>,cuts:Seq<Cut>,last:Cursor)->bool decreases xs.len(){
    cuts.len()==xs.len() && if xs.len()==0{s==last}else{
        physical(s,q,xs[0],cuts[0].0,cuts[0].1) && trace(cuts[0].1,cuts[0].0,xs.skip(1),cuts.skip(1),last)
    }
}
pub proof fn all_schedules(s:Cursor,q:usize,xs:Seq<Event>,cuts:Seq<Cut>,t:Cursor)
    requires valid(s),minimum(s)<=q<=limit(s),trace(s,q,xs,cuts,t),
    ensures run(s,xs)==Some(t),decreases xs.len(),
{
    if xs.len()>0{
        project(s,q,xs[0],cuts[0].0,cuts[0].1);
        all_schedules(cuts[0].1,cuts[0].0,xs.skip(1),cuts.skip(1),t);
    }
}
pub proof fn online_schedule(s:Cursor,xs:Seq<Event>,t:Cursor)
    requires valid(s),run(s,xs)==Some(t),
    ensures trace(s,minimum(s),xs,witness(s,xs),t),decreases xs.len(),
{
    if xs.len()>0{
        let n=advance(s,xs[0]).unwrap();realize(s,xs[0],n);
        online_schedule(n,xs.skip(1),t);
        let ws=witness(s,xs);assert(ws[0]==(minimum(n),n));
        assert(ws.skip(1) =~= witness(n,xs.skip(1)));
    }
}

pub proof fn monotone(s:Cursor,xs:Seq<Event>,t:Cursor)
    requires valid(s),run(s,xs)==Some(t),
    ensures valid(t),s.seen<=t.seen,s.returned<=t.returned,decreases xs.len(),
{
    if xs.len()>0{
        let n=advance(s,xs[0]).unwrap();realize(s,xs[0],n);
        monotone(n,xs.skip(1),t);
        match xs[0]{Event::Returned(Step::Progress(_))=>{},_=>{}}
    }
}
// Two samples of an unchanged returned cursor bracket the same outstanding
// offer once the peer has read ahead. A retry cannot explain the later sample.
pub proof fn same_offer(s:Cursor,xs:Seq<Event>,t:Cursor)
    requires valid(s),s.seen>s.returned,run(s,xs)==Some(t),t.returned==s.returned,
    ensures s.state is Pending,t.state is Pending,
        forall|i:int| 0<=i<xs.len() ==> #[trigger] xs[i] is Peer,
    decreases xs.len(),
{
    if xs.len()>0{
        let n=advance(s,xs[0]).unwrap();realize(s,xs[0],n);
        monotone(n,xs.skip(1),t);
        match xs[0]{Event::Returned(Step::Progress(_))=>{},_=>{}}
        assert(xs[0] is Peer);
        same_offer(n,xs.skip(1),t);
        assert forall|i:int| 0<=i<xs.len() implies #[trigger] xs[i] is Peer by {
            if i>0{assert(xs[i]==xs.skip(1)[i-1]);}
        }
    }
}

pub struct Flight<I:Io>{owner:usize,stream:I,wire:Vec<u8>,cursor:Cursor}
impl<I:Io> Flight<I>{
    pub closed spec fn owner(&self)->usize{self.owner}
    pub closed spec fn stream(&self)->I{self.stream}
    pub closed spec fn wire(&self)->Seq<u8>{self.wire@}
    pub closed spec fn cursor(&self)->Cursor{self.cursor}
    pub open spec fn valid(&self)->bool{self.wire().len()==61474 && valid(self.cursor())}

    // The environment supplies the addressed transfer length. Bytes come only
    // from the existing enrolled sender's frame. Empty success means a local event.
    pub fn observe(&mut self,owner:usize,e:Event)->(out:Option<Vec<u8>>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).wire()==old(self).wire(),final(self).owner()==old(self).owner(),
            final(self).stream()==old(self).stream(),
            out.is_some()==(owner==old(self).owner() && advance(old(self).cursor(),e).is_some()),
            out.is_none() ==> *final(self)==*old(self),
            out matches Some(v) ==> advance(old(self).cursor(),e)==Some(final(self).cursor()) &&
                v@==old(self).wire().subrange(old(self).cursor().seen as int,final(self).cursor().seen as int),
    {
        if owner!=self.owner{return None;}
        let s=self.cursor;
        let end=if s.returned<4{4usize}else{61474usize};
        let limit=if matches!(s.state,Writer::Pending){end}else{s.returned};
        match e {
            Event::Begin if matches!(s.state,Writer::Ready)=>self.cursor.state=Writer::Pending,
            Event::Peer(n) if n>0 && n<=limit-s.seen=>{
                self.cursor.seen=s.seen+n;
                let mut v=Vec::new();let mut j=s.seen;
                while j<self.cursor.seen
                    invariant s.seen<=j<=self.cursor.seen<=self.wire.len(),
                        v@==self.wire@.subrange(s.seen as int,j as int),
                    decreases self.cursor.seen-j,
                {
                    v.push(self.wire[j]);
                    proof{assert(self.wire@.subrange(s.seen as int,j as int+1) =~=
                        self.wire@.subrange(s.seen as int,j as int).push(self.wire@[j as int]));}
                    j+=1;
                }
                proof{realize(s,e,self.cursor);}
                return Some(v);
            }
            Event::Returned(r) if matches!(s.state,Writer::Pending)=> match r{
                Step::Progress(n) if n<=end-s.returned && s.seen<=s.returned+n=>{
                    self.cursor.returned=s.returned+n;
                    self.cursor.state=if n==0{Writer::Failed}else if self.cursor.returned==61474{Writer::Finished}else{Writer::Ready};
                }
                Step::Interrupted if s.seen<=s.returned=>self.cursor.state=Writer::Ready,
                Step::Failed if s.seen<=s.returned=>self.cursor.state=Writer::Failed,
                _=>return None,
            },
            _=>return None,
        }
        proof{realize(s,e,self.cursor);assert(self.wire@.subrange(s.seen as int,s.seen as int) =~= seq![]);}
        Some(Vec::new())
    }
}
impl<P:Primitives,I:Io> Response<P,I>{
    pub fn begin_observable(self,owner:usize,pc:usize)->(result:Result<Flight<I>,Self>)
        requires self.valid(),
        ensures result.is_ok()==(owner==self.owner() && pc==BEFORE_WRITE && self.state() is Buffered),
            result matches Err(s) ==> s==self,
            result matches Ok(f) ==> f.valid() && f.owner()==self.owner() && f.stream()==self.stream() &&
                f.cursor()==initial() && f.wire()==effects::frame(self.expected()),
    {
        if owner!=self.worker || pc!=BEFORE_WRITE || !matches!(self.phase,Phase::Buffered){return Err(self);}
        let mut wire=vec![0u8;4];
        offer::write_word(&mut wire,0,self.buffer.len() as u32);
        proof{assert(wire@.subrange(0,4) =~= wire@);}
        let mut body=self.buffer;
        wire.append(&mut body);
        Ok(Flight{owner:self.worker,stream:self.stream,wire,cursor:Cursor{returned:0,seen:0,state:Writer::Ready}})
    }
}
}
