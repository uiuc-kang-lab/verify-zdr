//! Stopped recipient comparison for arbitrary terminal publication outcomes.
use crate::{addressed::Address,joint as j,pipe_pages as pg,reader_tail as r,staged_output as st,
    write_skew as skew};
use vstd::prelude::*;

verus! {
// The no-record arm has no answer to append. The terminal bit comes from
// protected child completion; an empty queue during execution is insufficient.
pub enum State {
    Answer(st::Output),
    Absent{pipe:r::Reader,finished:bool,passed:bool},
}
pub open spec fn pipe(s:State)->r::Reader {
    match s {State::Answer(a)=>a.reader,State::Absent{pipe,..}=>pipe}
}
pub open spec fn valid(owner:Address,s:State,m:Option<Seq<u8>>,page:nat,slots:nat)->bool {
    match s {
        State::Answer(a)=>m.is_some() && st::custody(owner,a,m.unwrap()) && st::valid(a,page,slots,m.unwrap()),
        State::Absent{pipe,finished,passed}=>m.is_none() && r::valid(pipe,page,slots)
            && (pipe.closed ==> passed) && (passed ==> finished),
    }
}
pub open spec fn prepare(owner:Address,s:State,page:nat,slots:nat,done:bool,gate:bool)
    ->(State,Seq<u8>,bool) {
    match s {
        State::Answer(a)=>{
            let (next,added)=st::prepare(st::collect(owner,a,done),page,slots,gate);
            (State::Answer(next),added,next.sent)
        },
        State::Absent{pipe,finished,passed}=>{
            let terminal=finished || done;
            let ready=passed || (terminal && gate);
            (State::Absent{pipe,finished:terminal,passed:ready},Seq::empty(),ready)
        },
    }
}
pub open spec fn observe(owner:Address,s:State,close:bool,req:skew::Probe)->(State,Seq<j::PrivateReply>) {
    let (reader,rows)=r::step(owner,pipe(s),close,req);
    (match s {
        State::Answer(a)=>State::Answer(st::Output{reader,..a}),
        State::Absent{finished,passed,..}=>State::Absent{pipe:reader,finished,passed},
    },rows)
}

pub proof fn transition(owner:Address,s:State,m:Option<Seq<u8>>,page:nat,slots:nat,done:bool,
    gate:bool,close:bool,req:skew::Probe)
    requires valid(owner,s,m,page,slots),
    ensures ({
        let (next,added,ok)=prepare(owner,s,page,slots,done,gate);
        let (out,rows)=observe(owner,next,ok && close,req);
        &&& pipe(next).data==pipe(s).data+added && r::valid(pipe(next),page,slots)
        &&& valid(owner,out,m,page,slots)
        &&& added.len()>0 ==> m==Some(added)
        &&& match s {
            State::Answer(a)=>{let (b,q)=st::deliver(owner,st::collect(owner,a,done),page,slots,gate,close,req);
                out==State::Answer(b) && rows==q},
            State::Absent{..}=>added.len()==0,
        }
    }),
{
    let (next,added,ok)=prepare(owner,s,page,slots,done,gate);
    match s {
        State::Answer(a)=>{
            st::transition(owner,a,page,slots,m.unwrap(),done,gate,close,req);
            if st::eligible(st::collect(owner,a,done),page,slots,gate) {
                pg::append_shape(a.reader.layout,page,slots,m.unwrap().len());
            }
        },
        State::Absent{pipe,..}=>r::same_bytes(owner,pipe,pipe,page,slots,ok && close,ok && close,req),
    }
    if added.len()==0 {assert(pipe(s).data+added =~= pipe(s).data);}
}

pub open spec fn world<S,A,C,P>(owner:Address,page:nat,slots:nat,net:st::Backend<S,A,C,P>)
    ->j::World<(S,State),(C,bool),P,skew::Probe,A> {
    |s:(S,State),req:skew::Probe,act:A,t:(C,bool)| {
        let (next,public,gate,close)=net(s.0,act,t.0);
        let (out,_,ok)=prepare(owner,s.1,page,slots,t.1,gate);
        let (observed,rows)=observe(owner,out,ok && close,req);
        ((next,observed),public,rows)
    }
}

// After a collection timeout the recipient writer is still owned by the
// launcher. The write opportunity passes empty, followed by the close gate.
// Completion of the child may change independently at any subsequent cut.
pub open spec fn timed_out<S,A,C,P>(owner:Address,net:st::Backend<S,A,C,P>)
    ->j::World<(S,r::Reader,bool),(C,bool),P,skew::Probe,A> {
    |s:(S,r::Reader,bool),req:skew::Probe,act:A,t:(C,bool)| {
        let (next,public,write,close)=net(s.0,act,t.0);
        let passed=s.2 || write;
        let (reader,replies)=r::step(owner,s.1,passed && close,req);
        ((next,reader,passed),public,replies)
    }
}

pub proof fn timeout_suffix<S,A,C,P>(owner:Address,page:nat,slots:nat,net:st::Backend<S,A,C,P>,
    env:j::Env<P,skew::Probe>,host:j::Host<P,A>,s:S,pipe:r::Reader,passed:bool,
    h:j::History<P>,tape:Seq<(C,bool)>)
    ensures j::run(timed_out(owner,net),env,host,(s,pipe,passed),h,tape)==j::run(
        world(owner,page,slots,net),env,host,(s,State::Absent{pipe,finished:true,passed}),h,tape),
    decreases tape.len(),
{
    if tape.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let (next,x)=j::advance(timed_out(owner,net),host,(s,pipe,passed),h,cmd,tape[0]);
        let (out,y)=j::advance(world(owner,page,slots,net),host,
            (s,State::Absent{pipe,finished:true,passed}),h,cmd,tape[0]);
        assert(out==(next.0,State::Absent{pipe:next.1,finished:true,passed:next.2}) && x==y);
        timeout_suffix(owner,page,slots,net,env,host,next.0,next.1,next.2,h.push(x),tape.skip(1));
    }
}

// Compare actual appends on each arm. Merely having a different protected
// outcome or passing a zero-length write opportunity is not visible.
pub open spec fn first<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,
    left:st::Backend<S,A,C,P>,right:st::Backend<R,A,T,P>,env:j::Env<P,skew::Probe>,host:j::Host<P,A>,
    s:(S,State),v:(R,State),h:j::History<P>,lc:Seq<(C,bool)>,rc:Seq<(T,bool)>)->Option<st::Cause>
    decreases lc.len(),
{
    if lc.len()==0 || rc.len()==0 || env(h).is_none() {None} else {
        let cmd=env(h).unwrap();let act=host(j::host_history(h),cmd.1);
        let (_,_,lg,_)=left(s.0,act,lc[0].0);let (_,_,rg,_)=right(v.0,act,rc[0].0);
        let (lp,lbytes,_)=prepare(owner,s.1,page,slots,lc[0].1,lg);
        let (_,rbytes,_)=prepare(owner,v.1,page,slots,rc[0].1,rg);
        let (a,x)=j::advance(world(owner,page,slots,left),host,s,h,cmd,lc[0]);
        let (b,y)=j::advance(world(owner,page,slots,right),host,v,h,cmd,rc[0]);
        if x.public!=y.public {Some(st::Cause::Public)}
        else if lbytes!=rbytes {Some(st::Cause::Admission)}
        else if pipe(a.1).closed!=pipe(b.1).closed && r::samples_close(owner,pipe(lp).data.len(),cmd.0) {
            Some(st::Cause::Closure)
        } else {first(owner,page,slots,left,right,env,host,a,b,h.push(x),lc.skip(1),rc.skip(1))}
    }
}

#[verifier::spinoff_prover]
#[verifier::rlimit(40)]
pub proof fn joint<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,
    left:st::Backend<S,A,C,P>,right:st::Backend<R,A,T,P>,env:j::Env<P,skew::Probe>,host:j::Host<P,A>,
    s:(S,State),v:(R,State),lm:Option<Seq<u8>>,rm:Option<Seq<u8>>,h:j::History<P>,
    lc:Seq<(C,bool)>,rc:Seq<(T,bool)>)
    requires lc.len()==rc.len(),pipe(s.1).data==pipe(v.1).data,
        valid(owner,s.1,lm,page,slots),valid(owner,v.1,rm,page,slots),
    ensures ({
        let l=world(owner,page,slots,left);let rr=world(owner,page,slots,right);
        let different=j::run(l,env,host,s,h,lc)!=j::run(rr,env,host,v,h,rc);
        let hit=first(owner,page,slots,left,right,env,host,s,v,h,lc,rc);
        &&& different ==> hit.is_some()
        &&& hit==Some(st::Cause::Public) || hit==Some(st::Cause::Closure) ==> different
        &&& (lm.is_none() || lm.unwrap().len()==0) && (rm.is_none() || rm.unwrap().len()==0)
            ==> hit!=Some(st::Cause::Admission)
    }),
    decreases lc.len(),
{
    let l=world(owner,page,slots,left);let rr=world(owner,page,slots,right);
    j::exact_first(l,rr,env,host,s,v,h,lc,rc);
    if lc.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let act=host(j::host_history(h),cmd.1);
        let (_,_,lg,le)=left(s.0,act,lc[0].0);let (_,_,rg,re)=right(v.0,act,rc[0].0);
        transition(owner,s.1,lm,page,slots,lc[0].1,lg,le,cmd.0);
        transition(owner,v.1,rm,page,slots,rc[0].1,rg,re,cmd.0);
        let (lp,lbytes,lo)=prepare(owner,s.1,page,slots,lc[0].1,lg);
        let (rp,rbytes,ro)=prepare(owner,v.1,page,slots,rc[0].1,rg);
        if lbytes.len()==0 && rbytes.len()==0 {assert(lbytes =~= rbytes);}
        let (a,x)=j::advance(l,host,s,h,cmd,lc[0]);let (b,y)=j::advance(rr,host,v,h,cmd,rc[0]);
        if x.public==y.public && lbytes==rbytes {
            r::same_bytes(owner,pipe(lp),pipe(rp),page,slots,lo && le,ro && re,cmd.0);
            if x==y {
                joint(owner,page,slots,left,right,env,host,a,b,lm,rm,h.push(x),lc.skip(1),rc.skip(1));
                j::exact_first(l,rr,env,host,a,b,h.push(x),lc.skip(1),rc.skip(1));
            }
        }
    }
}
}

verus! {
pub type Pair<S,R,C,T,P,A>=j::Pair<(S,State),(R,State),(C,bool),(T,bool),P,skew::Probe,A>;
pub type Case<S,R,C,T,P,A>=(Pair<S,R,C,T,P,A>,Option<Seq<u8>>,Option<Seq<u8>>);

pub open spec fn qualified<S,R,C,T,P,A>(owner:Address,page:nat,slots:nat,z:Case<S,R,C,T,P,A>)->bool {
    let p=z.0;
    pipe(p.left.1).data==pipe(p.right.1).data && valid(owner,p.left.1,z.1,page,slots) &&
        valid(owner,p.right.1,z.2,page,slots)
}

pub proof fn acceptance<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,
    left:st::Backend<S,A,C,P>,right:st::Backend<R,A,T,P>,rows:Seq<(Case<S,R,C,T,P,A>,nat)>)
    requires forall|i:int| 0<=i<rows.len() ==> qualified(owner,page,slots,(#[trigger] rows[i]).0),
    ensures ({
        let l=world(owner,page,slots,left);let r=world(owner,page,slots,right);
        let a=|z:Case<S,R,C,T,P,A>| j::bit(l,j::ltrial(z.0));
        let b=|z:Case<S,R,C,T,P,A>| j::bit(r,j::rtrial(z.0));
        let e=|z:Case<S,R,C,T,P,A>| {let p=z.0;
            if first(owner,page,slots,left,right,p.env,p.host,p.left,p.right,Seq::empty(),
                j::ltrial(p).tape,j::rtrial(p).tape).is_some() {1nat} else {0}};
        let x=crate::write_continuation::weighted(rows,a);
        let y=crate::write_continuation::weighted(rows,b);
        let risk=crate::write_continuation::weighted(rows,e);
        &&& x<=y+risk && y<=x+risk
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let ((p,lm,rm),w)=rows[0];
        let l=j::ltrial(p);let r=j::rtrial(p);
        joint(owner,page,slots,left,right,p.env,p.host,p.left,p.right,lm,rm,Seq::empty(),l.tape,r.tape);
        let e=if first(owner,page,slots,left,right,p.env,p.host,p.left,p.right,Seq::empty(),
            l.tape,r.tape).is_some() {1nat} else {0};
        let a=j::bit(world(owner,page,slots,left),l);let b=j::bit(world(owner,page,slots,right),r);
        assert(w*a<=w*b+w*e && w*b<=w*a+w*e) by(nonlinear_arith)
            requires a<=b+e,b<=a+e,w>=0;
        let rest=rows.drop_first();
        assert forall|i:int| 0<=i<rest.len() implies qualified(owner,page,slots,(#[trigger] rest[i]).0)
            by {assert(rest[i]==rows[i+1]);}
        acceptance(owner,page,slots,left,right,rest);
    }
}
}

verus! {
// A zero-byte authorized write fits even in a full pipe. With common
// completion and public opportunities its recipient view equals abstention.
pub proof fn empty_and_absent<S,A,C,P>(owner:Address,page:nat,slots:nat,net:st::Backend<S,A,C,P>,
    env:j::Env<P,skew::Probe>,host:j::Host<P,A>,s:S,answer:st::Output,quiet:r::Reader,
    h:j::History<P>,t:Seq<(C,bool)>)
    requires valid(owner,State::Answer(answer),Some(Seq::empty()),page,slots),
        r::valid(quiet,page,slots),quiet.data==answer.reader.data,quiet.closed==answer.reader.closed,
    ensures ({
        let w=world(owner,page,slots,net);
        let q=State::Absent{pipe:quiet,finished:answer.held.is_some() || answer.sent,passed:answer.sent};
        j::run(w,env,host,(s,State::Answer(answer)),h,t)==j::run(w,env,host,(s,q),h,t)
    }),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let act=host(j::host_history(h),cmd.1);
        let (_,_,gate,close)=net(s,act,t[0].0);
        let q=State::Absent{pipe:quiet,finished:answer.held.is_some() || answer.sent,passed:answer.sent};
        let left=State::Answer(answer);
        transition(owner,left,Some(Seq::empty()),page,slots,t[0].1,gate,close,cmd.0);
        st::transition(owner,answer,page,slots,Seq::empty(),t[0].1,gate,close,cmd.0);
        let (p,_,sent)=prepare(owner,left,page,slots,t[0].1,gate);
        r::same_bytes(owner,pipe(p),quiet,page,slots,sent && close,sent && close,cmd.0);
        let w=world(owner,page,slots,net);
        let (a,x)=j::advance(w,host,(s,left),h,cmd,t[0]);
        let (b,y)=j::advance(w,host,(s,q),h,cmd,t[0]);
        assert(x==y);
        let out=a.1->Answer_0;
        assert(b.1==State::Absent{pipe:pipe(b.1),finished:out.held.is_some() || out.sent,passed:out.sent});
        empty_and_absent(owner,page,slots,net,env,host,a.0,out,pipe(b.1),h.push(x),t.skip(1));
    }
}
}
