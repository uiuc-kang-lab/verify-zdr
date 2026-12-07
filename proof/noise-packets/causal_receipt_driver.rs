//! Bounded public packet testing with interleaved releases, polls and closure.
use finite_receipt_program as program;
use program::{Entry,Node,Program,Read};
use receipt_observer::{select,Released};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use confined_boundary::{receipt_channel_hybrid::{self as wire,Packets},receipt_channel_trace as channel,
    receipt_attempts::{first,origin},transcript::{self,History,Lane}};
#[cfg(verus_keep_ghost)]
use receipt_observer::{releases,value_at};

verus! {
pub open spec fn refines(a:Packets,b:Packets)->bool {
    (a.request is Some ==> a.request==b.request) && (a.receipt is Some ==> a.receipt==b.receipt)
}
pub open spec fn ready(a:Packets,w:nat,start:nat,op:Read,closed:bool)->bool {
    let n=program::delivered(a,w,start,op.limit as nat);
    closed || (a.request is Some && a.receipt is Some) || n==op.limit || start+n>=w
}
pub proof fn safe_read(a:Packets,b:Packets,w:nat,start:nat,op:Read,closed:bool)
    requires refines(a,b), closed ==> a==b, ready(a,w,start,op,closed),
    ensures program::delivered(a,w,start,op.limit as nat)==program::delivered(b,w,start,op.limit as nat),
        program::probe(a,w,start,op)==program::probe(b,w,start,op),
{
    assert(program::extent(a,w)<=program::extent(b,w));
    let n=program::delivered(a,w,start,op.limit as nat);
    if op.offset<n {
        let pos=start+op.offset as nat;
        assert(a.request is Some && b.request==a.request);
        if pos>=4+a.request.unwrap().len() {assert(a.receipt is Some && a.receipt==b.receipt);}
        assert(value_at(a,w,w,pos)==value_at(b,w,w,pos));
    }
}
pub type Fields=spec_fn(Lane)->Packets;
pub open spec fn projected(r:Seq<channel::Release>)->Fields {
    |l:Lane| wire::packets(channel::readouts(r),l)
}
pub proof fn later_fields(first:Seq<channel::Release>,extra:Seq<channel::Release>,l:Lane)
    ensures refines(projected(first)(l),projected(first+extra)(l)),
    decreases extra.len(),
{
    if extra.len()>0 {
        let prior=first+extra.drop_last();let full=first+extra;
        later_fields(first,extra.drop_last(),l);
        assert(full.drop_last() =~= prior);
        assert(channel::readouts(full).drop_last() =~= channel::readouts(prior));
    } else { assert(first+extra =~= first); }
}

pub open spec fn run(p:Program,f:Fields,index:usize,entries:Seq<Entry>,fuel:nat)->bool
    decreases fuel,
{
    if fuel==0 || entries.len()>=p.budget {program::answer(p,index)}
    else {match program::node(p,index) {
        Node::Halt(b)=>b,
        Node::Read(op)=>if entries.len()>=op.poll_before {p.fallback} else {
            let l=op.poll().lane;
            let (cursor,written)=program::latest(entries,l).unwrap_or((0u64,op.first_cut));
            let n=program::delivered(f(l),written as nat,cursor as nat,op.limit as nat);
            let value=program::probe(f(l),written as nat,cursor as nat,op);
            let next=Entry{session:op.session,reverse:op.reverse,cursor:(cursor+n) as u64,written};
            run(p,f,if value==op.expected {op.yes} else {op.no},entries.push(next),(fuel-1) as nat)
        }
    }}
}

// Identify the step interpreter with the previously verified CryptoVerif public-channel tester.
pub proof fn wire_run(p:Program,r:Seq<channel::Release>,h:History,entries:Seq<Entry>,fuel:nat)
    requires entries.len()==h.len(),
        forall|l:Lane| #[trigger] program::accurate(p,h,entries,l),
    ensures run(p,projected(r),program::pc(p,h),entries,fuel)==program::answer(p,
        program::pc(p,wire::replay((p,channel::readouts(r)),program::policy(),program::schedule()(p),h,fuel))),
    decreases fuel,
{
    if fuel>0 && program::schedule()(p)(h) is Some {
        let op=program::node(p,program::pc(p,h))->Read_0;
        let l=op.poll().lane;
        let (cursor,written)=program::latest(entries,l).unwrap_or((0u64,op.first_cut));
        assert(program::accurate(p,h,entries,l));
        if program::latest(entries,l) is None {assert(origin(h,l) =~= h);}
        assert(cursor==transcript::consumed(h,l) && written==program::announced(p,origin(h,l)));
        let net=(p,channel::readouts(r));
        let out=wire::wire_step(net,program::policy(),h,op.poll());
        program::wire_read(p,net.1,h,op);
        let next=Entry{session:op.session,reverse:op.reverse,cursor:(cursor+out.bytes.len()) as u64,written};
        assert(cursor+out.bytes.len()<=u64::MAX);
        assert forall|k:Lane| #[trigger] program::accurate(p,h.push(out),entries.push(next),k) by {
            program::append_entry(p,h,entries,next,out,k);
        }
        assert(h.push(out).drop_last() =~= h);
        wire_run(p,r,h.push(out),entries.push(next),(fuel-1) as nat);
    }
}
pub proof fn existing_test(p:Program,r:Seq<channel::Release>,maximum:nat)
    ensures run(p,projected(r),p.start,Seq::empty(),maximum)
        ==channel::driver_test(program::policy(),program::schedule(),program::observer(),maximum)((p,r)),
{
    assert forall|l:Lane| #[trigger] program::accurate(p,Seq::empty(),Seq::empty(),l) by {}
    wire_run(p,r,Seq::empty(),Seq::empty(),maximum);
}

// Both experiments have the same empty release prefix at the time of the first
// poll. Stopping there and releasing any valid request later require different
// completed-trace answers, even for a program that tests only byte presence.
pub proof fn undecidable_prefix(p:Program,op:Read,raw:Seq<u8>,frame:Seq<u8>,counter:[u8;8])
    requires p.start==0,p.budget>0,program::node(p,0)==Node::Read(op),
        op.limit==1,op.offset==0,op.first_cut==1,op.poll_before>0,op.expected is None,
        op.yes==1,op.no==2,program::node(p,1)==Node::Halt(true),program::node(p,2)==Node::Halt(false),
    ensures ({
        let l=op.poll().lane;
        let next=seq![channel::Release::InitSend{lane:l,counter,ciphertext:raw,frame}];
        let test=channel::driver_test(program::policy(),program::schedule(),program::observer(),1nat);
        test((p,Seq::empty())) && !test((p,next))
    }),
{
    let l=op.poll().lane;
    let e=channel::Release::InitSend{lane:l,counter,ciphertext:raw,frame};
    let next=seq![e];let empty=Seq::<channel::Release>::empty();
    assert(next.drop_last() =~= empty);
    assert(next =~= empty.push(e));
    reveal_with_fuel(channel::readouts,2);
    reveal_with_fuel(wire::packets,2);
    assert(channel::readouts(next).drop_last() =~= Seq::empty());
    assert(projected(next)(l).request==Some(raw));
    assert(program::probe(projected(next)(l),1,0,op) is Some);
    existing_test(p,empty,1);existing_test(p,next,1);
    reveal_with_fuel(run,2);
}

pub enum Status {Wait,Advanced,Done(bool)}
pub struct Driver<'a> {
    program:Program<'a>, maximum:usize, pc:usize, inputs:Vec<Released<'a>>,
    entries:Vec<Entry>, closed:Vec<(u64,bool)>, ended:bool,
}
impl<'a> Driver<'a> {
    pub closed spec fn p(&self)->Program<'a>{self.program}
    pub closed spec fn limit(&self)->nat {self.maximum as nat}
    pub closed spec fn seen(&self)->Seq<channel::Release>{releases(self.inputs@)}
    pub closed spec fn count(&self)->nat {self.entries@.len()}
    pub closed spec fn stopped(&self)->bool {self.ended}
    pub closed spec fn lane_closed(&self,l:Lane)->bool {
        self.ended || (l.0<=u64::MAX && self.closed@.contains((l.0 as u64,l.1)))
    }
    pub closed spec fn possible(&self,f:Fields)->bool {
        forall|l:Lane| refines(#[trigger] projected(self.seen())(l),f(l)) &&
            (self.lane_closed(l) ==> projected(self.seen())(l)==f(l))
    }
    pub open spec fn compatible(&self,extra:Seq<channel::Release>)->bool {
        forall|l:Lane| self.lane_closed(l) ==> #[trigger] projected(self.seen()+extra)(l)==projected(self.seen())(l)
    }
    pub proof fn future(&self,extra:Seq<channel::Release>)
        requires self.compatible(extra),
        ensures self.possible(projected(self.seen()+extra)),
    {
        assert forall|l:Lane| refines(#[trigger] projected(self.seen())(l),projected(self.seen()+extra)(l)) &&
            (self.lane_closed(l) ==> projected(self.seen())(l)==projected(self.seen()+extra)(l)) by {
            later_fields(self.seen(),extra,l);
        }
    }
    pub closed spec fn valid(&self)->bool {
        &&& self.count()<=self.maximum && self.count()<=self.program.budget
        &&& forall|f:Fields| self.possible(f) ==> #[trigger] run(self.program,f,self.pc,self.entries@,
            (self.maximum-self.count()) as nat)==run(self.program,f,self.program.start,Seq::empty(),self.maximum as nat)
    }
    proof fn remaining(&self,f:Fields)
        requires self.valid(),self.possible(f),
        ensures run(self.program,f,self.pc,self.entries@,(self.maximum-self.count()) as nat)
            ==run(self.program,f,self.program.start,Seq::empty(),self.maximum as nat),
    {}
    proof fn done(&self,b:bool)
        requires self.valid(), (self.pc>=self.program.code.len() || program::node(self.program,self.pc) is Halt ||
            self.maximum==self.count() || self.program.budget==self.count() ||
            (program::node(self.program,self.pc) is Read && self.count()>=program::node(self.program,self.pc)->Read_0.poll_before)),
            b==program::answer(self.program,self.pc),
        ensures forall|f:Fields| self.possible(f) ==> b==#[trigger] run(self.p(),f,self.p().start,Seq::empty(),self.limit()),
            forall|extra:Seq<channel::Release>| #[trigger] self.compatible(extra) ==> b==
                channel::driver_test(program::policy(),program::schedule(),program::observer(),self.limit())((self.p(),self.seen()+extra)),
    {
        assert forall|f:Fields| self.possible(f) implies b==#[trigger] run(self.p(),f,self.p().start,Seq::empty(),self.limit()) by {
            self.remaining(f);
        }
        assert forall|extra:Seq<channel::Release>| #[trigger] self.compatible(extra) implies b==
            channel::driver_test(program::policy(),program::schedule(),program::observer(),self.limit())((self.p(),self.seen()+extra)) by {
            self.future(extra);
            existing_test(self.p(),self.seen()+extra,self.limit());
        }
    }
    pub fn new(p:Program<'a>,maximum:usize)->(s:Self)
        ensures s.valid(),s.seen().len()==0,s.count()==0,s.p()==p,s.limit()==maximum,!s.stopped(),
    { let pc=p.start; Self{program:p,maximum,pc,inputs:Vec::new(),entries:Vec::new(),closed:Vec::new(),ended:false} }

    fn is_closed(&self,id:u64,reverse:bool)->(b:bool)
        ensures b==self.lane_closed((id as nat,reverse)),
    {
        if self.ended {return true;}
        let mut i=0usize;
        while i<self.closed.len()
            invariant i<=self.closed.len(), forall|j:int| 0<=j<i ==> #[trigger] self.closed@[j]!=(id,reverse),
            decreases self.closed.len()-i,
        {
            if self.closed[i].0==id && self.closed[i].1==reverse {return true;}
            i+=1;
        }
        false
    }
    pub fn close_lane(&mut self,id:u64,reverse:bool)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).seen()==old(self).seen(),final(self).count()==old(self).count(),
            final(self).lane_closed((id as nat,reverse)),final(self).stopped()==old(self).stopped(),
    {
        if !self.is_closed(id,reverse) {
            self.closed.push((id,reverse));
            assert(self.closed@[self.closed.len()-1]==(id,reverse));
            assert(self.closed@.contains((id,reverse)));
        }
        assert forall|l:Lane| old(self).lane_closed(l) implies #[trigger] self.lane_closed(l) by {
            if !self.ended {
                let t=(l.0 as u64,l.1);
                assert(old(self).closed@.contains(t));
                let i=choose|i:int| 0<=i<old(self).closed.len() && old(self).closed@[i]==t;
                assert(self.closed@[i]==t);
            }
        }
        assert forall|f:Fields| self.possible(f) implies #[trigger] run(self.program,f,self.pc,self.entries@,
            (self.maximum-self.count()) as nat)==run(self.program,f,self.program.start,Seq::empty(),self.maximum as nat) by {
            assert forall|l:Lane| refines(#[trigger] projected(old(self).seen())(l),f(l)) &&
                (old(self).lane_closed(l) ==> projected(old(self).seen())(l)==f(l)) by {
                assert(refines(projected(self.seen())(l),f(l)));
            }
            old(self).remaining(f);
        }
    }
    pub fn end_releases(&mut self)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).stopped(),final(self).seen()==old(self).seen(),
            final(self).count()==old(self).count(),final(self).p()==old(self).p(),final(self).limit()==old(self).limit(),
    {
        self.ended=true;
        assert forall|f:Fields| self.possible(f) implies #[trigger] run(self.program,f,self.pc,self.entries@,
            (self.maximum-self.count()) as nat)==run(self.program,f,self.program.start,Seq::empty(),self.maximum as nat) by {
            assert forall|l:Lane| refines(#[trigger] projected(old(self).seen())(l),f(l)) &&
                (old(self).lane_closed(l) ==> projected(old(self).seen())(l)==f(l)) by {
                assert(f(l)==projected(self.seen())(l));
            }
            old(self).remaining(f);
        }
    }
    pub fn publish(&mut self,v:Released<'a>)->(accepted:bool)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).count()==old(self).count(),
            final(self).seen()==if accepted {old(self).seen().push(v.model())} else {old(self).seen()},
            accepted==!old(self).lane_closed(match v.model() {
                channel::Release::InitSend{lane,..}=>lane,channel::Release::ClientReceipt{lane,..}=>lane}),
    {
        let (id,rev)=match &v {Released::Request{session,reverse,..}=>(*session,*reverse),
            Released::Receipt{session,reverse,..}=>(*session,*reverse)};
        if self.is_closed(id,rev) {return false;}
        let ghost lane=(id as nat,rev);
        let ghost oldseen=self.seen(); let ghost z=v.model();
        self.inputs.push(v);
        assert(self.seen() =~= oldseen.push(z));
        assert(self.seen().drop_last() =~= oldseen);
        let ghost tr=channel::readouts(self.seen());
        assert(tr.drop_last() =~= channel::readouts(oldseen));
        assert forall|l:Lane| refines(#[trigger] projected(oldseen)(l),projected(self.seen())(l)) &&
            (l!=lane ==> projected(oldseen)(l)==projected(self.seen())(l)) by {}
        assert forall|f:Fields| self.possible(f) implies old(self).possible(f) by {
            assert forall|l:Lane| refines(#[trigger] projected(oldseen)(l),f(l)) &&
                (old(self).lane_closed(l) ==> projected(oldseen)(l)==f(l)) by {}
        }
        true
    }
    pub fn poll(&mut self)->(out:Status)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).seen()==old(self).seen(),final(self).stopped()==old(self).stopped(),
            final(self).p()==old(self).p(),final(self).limit()==old(self).limit(),
            out is Wait ==> !old(self).stopped() && *final(self)==*old(self),
            out is Advanced ==> final(self).count()==old(self).count()+1,
            out is Done ==> *final(self)==*old(self) && forall|f:Fields| final(self).possible(f) ==>
                out->Done_0==#[trigger] run(final(self).p(),f,final(self).p().start,Seq::empty(),final(self).limit()),
            out is Done ==> forall|extra:Seq<channel::Release>| #[trigger] final(self).compatible(extra) ==>
                out->Done_0==channel::driver_test(program::policy(),program::schedule(),program::observer(),final(self).limit())
                    ((final(self).p(),final(self).seen()+extra)),
    {
        let p=&self.program;let i=self.pc;
        if i>=p.code.len() {proof {self.done(p.fallback);} return Status::Done(p.fallback);}
        let op=match p.code[i] {Node::Halt(b)=>{proof {self.done(b);} return Status::Done(b);},Node::Read(op)=>op};
        if self.entries.len()>=self.maximum || self.entries.len()>=p.budget || self.entries.len()>=op.poll_before {
            proof {self.done(p.fallback);} return Status::Done(p.fallback);
        }
        assert(self.entries@.take(self.entries.len() as int) =~= self.entries@);
        let l=program::lookup(&self.entries,self.entries.len(),&op);
        let (cursor,written)=l.unwrap_or((0u64,op.first_cut));
        let fields=select(&self.inputs,op.session,op.reverse);
        let (n,v)=program::read(&fields,written,cursor,&op);
        let closed=self.is_closed(op.session,op.reverse);
        if !closed && (fields.raw.is_none() || fields.frame.is_none()) && n!=op.limit && cursor+n<written {
            return Status::Wait;
        }
        let next=Entry{session:op.session,reverse:op.reverse,cursor:cursor+n,written};
        self.entries.push(next);
        self.pc=if v==op.expected {op.yes} else {op.no};
        assert forall|f:Fields| self.possible(f) implies #[trigger] run(self.program,f,self.pc,self.entries@,
            (self.maximum-self.count()) as nat)==run(self.program,f,self.program.start,Seq::empty(),self.maximum as nat) by {
            let lane=op.poll().lane;
            assert(refines(projected(self.seen())(lane),f(lane)));
            safe_read(fields.model(),f(lane),written as nat,cursor as nat,op,closed);
            assert(old(self).possible(f));
            old(self).remaining(f);
            assert(program::node(self.program,old(self).pc)==Node::Read(op));
            assert((self.maximum-self.count()) as nat+1==(old(self).maximum-old(self).count()) as nat);
            assert(program::latest(old(self).entries@,lane).unwrap_or((0u64,op.first_cut))==(cursor,written));
            assert(self.entries@==old(self).entries@.push(next));
            assert(self.pc==if program::probe(f(lane),written as nat,cursor as nat,op)==op.expected {op.yes} else {op.no});
            assert(next==Entry{session:op.session,reverse:op.reverse,cursor:
                (cursor+program::delivered(f(lane),written as nat,cursor as nat,op.limit as nat)) as u64,written});
            assert(old(self).count()<self.maximum && old(self).count()<self.program.budget && old(self).count()<op.poll_before);
            assert(run(self.program,f,old(self).pc,old(self).entries@,(old(self).maximum-old(self).count()) as nat)
                ==run(self.program,f,self.pc,self.entries@,(self.maximum-self.count()) as nat));
        }
        Status::Advanced
    }
    // An explicit end marker freezes the game-output stream. No fairness or
    // arrival of another packet is needed to finish the remaining public polls.
    pub fn finish(&mut self)->(b:bool)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).seen()==old(self).seen(),
            b==channel::driver_test(program::policy(),program::schedule(),program::observer(),old(self).limit())
                ((old(self).p(),old(self).seen())),
    {
        let ghost p=self.p();let ghost r=self.seen();let ghost m=self.limit();
        self.end_releases();
        loop
            invariant self.valid(),self.seen()==r,self.stopped(),self.p()==p,self.limit()==m,
                r==old(self).seen(),p==old(self).p(),m==old(self).limit(),
            decreases m-self.count(),
        {
            match self.poll() {
                Status::Done(b)=>{
                    proof {
                        let f=projected(r);
                        assert(self.possible(f));
                        assert(b==run(p,f,p.start,Seq::empty(),m));
                        existing_test(p,r,m);
                    }
                    return b;
                }
                _=>{}
            }
        }
    }
}
}
