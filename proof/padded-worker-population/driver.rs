//! Executable observer over captured public worker frames.
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use crate::{routing as r,stopped,two,workers::Views};

verus! {
type Frame<'a> = Option<&'a [u8]>;
pub struct Transcript<'a> {
    pub offer:Frame<'a>,pub first:Frame<'a>,pub second:Frame<'a>,
    pub traffic:Option<(Frame<'a>,Frame<'a>)>,
}
pub open spec fn bytes(f:Frame)->Option<Seq<u8>> {
    match f {None=>None,Some(b)=>Some(b@)}
}
impl<'a> Transcript<'a> {
    pub open spec fn view(self)->two::View {
        two::View{history:stopped::History{offer:bytes(self.offer),first:bytes(self.first),second:bytes(self.second)},
            traffic:match self.traffic {None=>None,Some((a,b))=>Some((bytes(a),bytes(b)))}}
    }
    fn at(&self,phase:usize)->(out:Option<Frame<'a>>)
        requires phase<5,
        ensures match out {None=>r::slot(self.view(),phase as nat)==r::Slot::NoApplication,
            Some(None)=>r::slot(self.view(),phase as nat)==r::Slot::Absent,
            Some(Some(b))=>r::slot(self.view(),phase as nat)==r::Slot::Present(b@)},
    {
        if phase==0 {Some(self.offer)} else if phase==1 {Some(self.first)} else if phase==2 {Some(self.second)}
        else {match self.traffic {Some((a,b))=>Some(if phase==3 {a}else{b}),None=>None}}
    }
}
#[derive(Clone,Copy)]
struct Position {phase:usize,offset:usize}
impl Position {
    spec fn view(self)->r::Cursor {r::Cursor{phase:self.phase as nat,offset:self.offset as nat}}
}
pub enum Reply<'a> {ZeroBudget,MissingWorker,Finished,Absent,NoApplication,Bytes(&'a [u8],bool)}
impl<'a> Reply<'a> {
    pub open spec fn view(&self)->r::Answer {
        match self {Self::ZeroBudget=>r::Answer::ZeroBudget,Self::MissingWorker=>r::Answer::MissingWorker,
            Self::Finished=>r::Answer::Finished,Self::Absent=>r::Answer::Absent,Self::NoApplication=>r::Answer::NoApplication,
            Self::Bytes(b,short)=>r::Answer::Bytes(b@,*short)}
    }
}
pub struct Driver<'a> {roster:&'a [Transcript<'a>],positions:Vec<Position>}
impl<'a> Driver<'a> {
    pub closed spec fn views(&self)->Views {self.roster@.map(|_:int,t:Transcript|t.view())}
    pub closed spec fn cursors(&self)->Seq<r::Cursor> {self.positions@.map(|_:int,c:Position|c.view())}
    pub open spec fn valid(&self)->bool {r::valid(self.views(),self.cursors())}
    pub fn new(roster:&'a [Transcript<'a>])->(out:Self)
        ensures out.views()==roster@.map(|_:int,t:Transcript|t.view()),out.valid(),out.cursors()==r::initial(roster.len() as nat),
    {
        let mut positions:Vec<Position>=Vec::new();
        while positions.len()<roster.len()
            invariant positions.len()<=roster.len(),
                forall|i:int|0<=i<positions.len() ==> (#[trigger] positions@[i]).view()==r::origin(),
            decreases roster.len()-positions.len(),
        { positions.push(Position{phase:0,offset:0}); }
        let out=Self{roster,positions};
        proof {assert(out.cursors() =~= r::initial(roster.len() as nat));r::initialized(out.views());}
        out
    }
    pub fn read(&mut self,address:usize,budget:usize)->(out:Reply<'a>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).views()==old(self).views(),({
            let q=r::Read{address:address as nat,budget:budget as nat};let c=old(self).cursors();
            out.view()==r::answer(old(self).views(),c,q) && final(self).cursors()==r::next(c,q,out.view())
        }),
    {
        let ghost v=self.views();let ghost c=self.cursors();
        let ghost q=r::Read{address:address as nat,budget:budget as nat};
        proof {r::progress(v,c,q);}
        if budget==0 {return Reply::ZeroBudget;}
        if address>=self.roster.len() {return Reply::MissingWorker;}
        let pos=self.positions[address];
        assert(pos.view()==c[address as int]);
        if pos.phase>=5 {return Reply::Finished;}
        let mut new=Position{phase:pos.phase+1,offset:0};
        let out=match self.roster[address].at(pos.phase) {
            None=>Reply::NoApplication,
            Some(None)=>Reply::Absent,
            Some(Some(frame))=>{
                proof {r::resumed(v,c,q,frame@);}
                let left=frame.len()-pos.offset;
                let short=left<budget;
                let size=if short {left} else {budget};
                let end=pos.offset+size;
                if !short {new=Position{phase:pos.phase,offset:end};}
                Reply::Bytes(&frame[pos.offset..end],short)
            },
        };
        assert(out.view()==r::answer(v,c,q));
        self.positions.set(address,new);
        assert(self.cursors() =~= r::next(c,q,out.view()));
        out
    }
}

// The policy can inspect only the answer to its own selected read. No roster reference is passed.
pub trait Observer {
    spec fn history(&self)->r::History;
    spec fn policy(&self)->r::Policy;
    fn choose(&self)->(q:Option<(usize,usize)>)
        ensures (self.policy().choose)(self.history())==match q {None=>None,Some((a,b))=>Some(r::Read{address:a as nat,budget:b as nat})};
    fn record(&mut self,address:usize,budget:usize,reply:Reply)
        ensures final(self).policy()==old(self).policy(),final(self).history()==old(self).history().push(
            (r::Read{address:address as nat,budget:budget as nat},reply.view()));
    fn vote(&self)->(b:bool) ensures b==(self.policy().vote)(self.history());
}
pub fn observe<O:Observer>(d:&mut Driver,observer:&mut O,fuel:usize)->(accept:bool)
    requires old(d).valid(),
    ensures final(d).valid(),final(d).views()==old(d).views(),final(observer).policy()==old(observer).policy(),
        final(observer).history()==r::run(old(d).views(),old(d).cursors(),old(observer).history(),old(observer).policy(),fuel as nat),
        accept==(old(observer).policy().vote)(final(observer).history()),
{
    let mut left=fuel;
    while left>0
        invariant left<=fuel,d.valid(),d.views()==old(d).views(),observer.policy()==old(observer).policy(),
            r::run(d.views(),d.cursors(),observer.history(),observer.policy(),left as nat)==
                r::run(old(d).views(),old(d).cursors(),old(observer).history(),old(observer).policy(),fuel as nat),
        decreases left,
    {
        let ghost before=observer.history();let ghost c=d.cursors();
        let Some((a,b))=observer.choose() else {return observer.vote();};
        let reply=d.read(a,b);
        observer.record(a,b,reply);
        left-=1;
    }
    observer.vote()
}
}
