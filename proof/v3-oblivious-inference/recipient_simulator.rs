//! One public scheduler for armed, unresolved and expired sessions.
use crate::{addressed::Address,deferred_publication as dep,jittered_recipient::Clock,joint as j,
    public_deadlines as pd,staged_output as st,terminal_output as o,reader_tail as r,write_skew::Probe};
use vstd::prelude::*;

verus! {
pub enum Mode { Pending, Armed(nat), Expired }

pub open spec fn select(mode:Mode,event:Option<nat>,now:nat,deadline:nat)->Mode {
    match mode {
        Mode::Pending=>{
            if let Some(t)=event {
                if t<=deadline {Mode::Armed(t)} else {Mode::Expired}
            } else if now>=deadline {Mode::Expired} else {Mode::Pending}
        },
        _=>mode,
    }
}

pub open spec fn scheduler<S,A,C,P>(deadline:nat,net:Clock<S,A,C,P>,eof:spec_fn(P)->Option<nat>)
    ->st::Backend<(S,Mode),A,C,P> {
    |s:(S,Mode),a:A,c:C| {
        let (next,p,now,w,k)=net(s.0,a,c);
        let mode=select(s.1,eof(p),now,deadline);
        let (write,close)=match mode {
            Mode::Pending=>(false,false),
            Mode::Armed(t)=>{let (u,v)=pd::opportunities(Some(t),now);(w && u,k && v)},
            Mode::Expired=>(w && now>=deadline,k && now>=deadline),
        };
        ((next,mode),p,write,close)
    }
}

pub type Split<C>=((bool,bool),C);
pub open spec fn coins<C>(t:Seq<dep::Tick<C>>)->Seq<Split<C>> {
    t.map(|_:int,c:dep::Tick<C>| ((c.1,c.2),c.0))
}

// Only receive captures the protected result. Publication, completion and
// reader state are never arguments to the scheduler. The same proposal
// and publication functions are used for every protected result.
pub open spec fn ideal<S,A,C,P>(owner:Address,page:nat,slots:nat,private:dep::ProtectedResult,
    net:st::Backend<S,A,C,P>)->j::World<(dep::Phase,S),Split<C>,P,Probe,A> {
    let receive=|phase:dep::Phase,req:Probe,act:A,d:(S,P,bool,bool),k:(bool,bool)| {
        let local=|_:(),_a:A,_c:()| ((),(),d.2,d.3);
        let (next,_,rows)=dep::world(owner,page,slots,private,local)(((),phase),req,act,((),k.0,k.1));
        (next.1,(),rows)
    };
    let publish=|_s:S,_a:A,d:(S,P,bool,bool),_release:(),_c:C| (d.0,d.1);
    j::ideal(net,receive,publish)
}

pub proof fn public_step<S,A,C,P>(owner:Address,page:nat,slots:nat,left:dep::ProtectedResult,
    right:dep::ProtectedResult,net:st::Backend<S,A,C,P>,s:S,a:A,c:C,lp:dep::Phase,rp:dep::Phase,
    lq:Probe,rq:Probe,lk:(bool,bool),rk:(bool,bool))
    ensures ({
        let x=ideal(owner,page,slots,left,net)((lp,s),lq,a,(lk,c));
        let y=ideal(owner,page,slots,right,net)((rp,s),rq,a,(rk,c));
        &&& x.0.1==y.0.1 && x.1==y.1
        &&& x.1==net(s,a,c).1 && x.0.1==net(s,a,c).0
    }),
{}

pub proof fn refinement<S,A,C,P>(owner:Address,page:nat,slots:nat,p:dep::ProtectedResult,
    net:st::Backend<S,A,C,P>,env:j::Env<P,Probe>,host:j::Host<P,A>,s:S,phase:dep::Phase,
    h:j::History<P>,t:Seq<dep::Tick<C>>)
    ensures j::run(ideal(owner,page,slots,p,net),env,host,(phase,s),h,coins(t))==
        j::run(dep::world(owner,page,slots,p,net),env,host,(s,phase),h,t),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let (v,x)=j::advance(ideal(owner,page,slots,p,net),host,(phase,s),h,cmd,coins(t)[0]);
        let (u,y)=j::advance(dep::world(owner,page,slots,p,net),host,(s,phase),h,cmd,t[0]);
        match phase {dep::Phase::Waiting(_)=>{}, dep::Phase::Resolved(_)=>{}}
        assert(u==(v.1,v.0) && x==y);
        assert(coins(t).skip(1) =~= coins(t.skip(1)));
        refinement(owner,page,slots,p,net,env,host,v.1,v.0,h.push(x),t.skip(1));
    }
}

// Once the protected no-answer writer has passed its empty write and the
// public scheduler has expired, the two simulator constructions coincide.
// No monotonicity premise is needed for this equality.
pub proof fn expired_absent<S,A,C,P>(owner:Address,page:nat,slots:nat,deadline:nat,
    net:Clock<S,A,C,P>,eof:spec_fn(P)->Option<nat>,p:dep::ProtectedResult,env:j::Env<P,Probe>,
    host:j::Host<P,A>,s:S,pipe:r::Reader,h:j::History<P>,t:Seq<dep::Tick<C>>)
    ensures ({
        let phase=dep::Phase::Resolved(o::State::Absent{pipe,finished:true,passed:true});
        let mixed=ideal(owner,page,slots,p,scheduler(deadline,net,eof));
        let empty=crate::failure_simulator::ideal(owner,deadline,net);
        let public=t.map(|_:int,c:dep::Tick<C>| ((),c.0));
        &&& j::run(mixed,env,host,(phase,(s,Mode::Expired)),h,coins(t))==
            j::run(empty,env,host,(pipe,s),h,public)
    }),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let phase=dep::Phase::Resolved(o::State::Absent{pipe,finished:true,passed:true});
        let mixed=ideal(owner,page,slots,p,scheduler(deadline,net,eof));
        let empty=crate::failure_simulator::ideal(owner,deadline,net);
        let project=|_:int,c:dep::Tick<C>| ((),c.0);
        let public=t.map(project);
        let (u,x)=j::advance(mixed,host,(phase,(s,Mode::Expired)),h,cmd,coins(t)[0]);
        let (v,y)=j::advance(empty,host,(pipe,s),h,cmd,public[0]);
        assert(u==(dep::Phase::Resolved(o::State::Absent{pipe:v.0,finished:true,passed:true}),
            (v.1,Mode::Expired)) && x==y);
        assert(public.skip(1) =~= t.skip(1).map(project));
        assert(coins(t).skip(1) =~= coins(t.skip(1)));
        expired_absent(owner,page,slots,deadline,net,eof,p,env,host,v.1,v.0,h.push(x),t.skip(1));
    }
}

pub proof fn comparison<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,deadline:nat,
    actual_net:st::Backend<S,A,C,P>,net:Clock<R,A,T,P>,eof:spec_fn(P)->Option<nat>,
    z:dep::Trial<S,(R,Mode),A,C,T,P>)
    requires dep::qualified(owner,page,slots,z),z.rs.1==Mode::Pending,
    ensures ({
        let sim=scheduler(deadline,net,eof);
        let a=j::run(dep::world(owner,page,slots,z.left,actual_net),z.env,z.host,
            (z.ls,dep::Phase::Waiting(z.lp)),Seq::empty(),z.lc);
        let b=j::run(ideal(owner,page,slots,z.right,sim),z.env,z.host,
            (dep::Phase::Waiting(z.rp),z.rs),Seq::empty(),coins(z.rc));
        &&& a!=b ==> dep::charge(owner,page,slots,actual_net,sim,z)==1
    }),
{
    let sim=scheduler(deadline,net,eof);
    dep::both(owner,page,slots,z.weights,z.request,z.left,z.right,z.stop_l,z.stop_r,z.ls,z.rs,z.lp,z.rp,
        actual_net,sim,z.env,z.host,Seq::empty(),z.lc,z.rc);
    refinement(owner,page,slots,z.right,sim,z.env,z.host,z.rs,dep::Phase::Waiting(z.rp),Seq::empty(),z.rc);
}

pub proof fn application<S,R,A,C,T,P>(owner:Address,page:nat,slots:nat,deadline:nat,
    actual_net:st::Backend<S,A,C,P>,net:Clock<R,A,T,P>,eof:spec_fn(P)->Option<nat>,
    rows:Seq<(dep::Trial<S,(R,Mode),A,C,T,P>,nat)>)
    requires forall|i:int| 0<=i<rows.len() ==> ({
        let z=(#[trigger] rows[i]).0;
        dep::qualified(owner,page,slots,z) && z.rs.1==Mode::Pending
    }),
    ensures ({
        let sim=scheduler(deadline,net,eof);
        let x=crate::write_continuation::weighted(rows,|z:dep::Trial<S,(R,Mode),A,C,T,P>|
            dep::vote(owner,page,slots,actual_net,z.left,z.ls,z.lp,z.lc,z.env,z.host,z.test));
        let y=crate::write_continuation::weighted(rows,|z:dep::Trial<S,(R,Mode),A,C,T,P>|
            if (z.test)(j::run(ideal(owner,page,slots,z.right,sim),z.env,z.host,
                (dep::Phase::Waiting(z.rp),z.rs),Seq::empty(),coins(z.rc))) {1nat} else {0});
        let risk=crate::write_continuation::weighted(rows,|z:dep::Trial<S,(R,Mode),A,C,T,P>|
            dep::charge(owner,page,slots,actual_net,sim,z));
        &&& x<=y+risk && y<=x+risk
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let (z,w)=rows[0];let sim=scheduler(deadline,net,eof);
        comparison(owner,page,slots,deadline,actual_net,net,eof,z);
        let x=dep::vote(owner,page,slots,actual_net,z.left,z.ls,z.lp,z.lc,z.env,z.host,z.test);
        let y=if (z.test)(j::run(ideal(owner,page,slots,z.right,sim),z.env,z.host,
            (dep::Phase::Waiting(z.rp),z.rs),Seq::empty(),coins(z.rc))) {1nat} else {0};
        let e=dep::charge(owner,page,slots,actual_net,sim,z);
        assert(w*x<=w*y+w*e && w*y<=w*x+w*e) by(nonlinear_arith)
            requires x<=y+e,y<=x+e;
        let rest=rows.drop_first();
        assert forall|i:int| 0<=i<rest.len() implies ({
            let z=(#[trigger] rest[i]).0; dep::qualified(owner,page,slots,z) && z.rs.1==Mode::Pending
        }) by {assert(rest[i]==rows[i+1]);}
        application(owner,page,slots,deadline,actual_net,net,eof,rest);
    }
}
}

verus! {
pub type PublicWake<S,A,C,P>=spec_fn(S,A,C)->(S,P,nat);
pub open spec fn wake_backend<S,A,C,P>(word:nat,net:PublicWake<S,A,C,P>)->st::Backend<S,A,C,P> {
    |s:S,a:A,coin:C| {
        let (next,row,g)=net(s,a,coin);
        let (w,c)=crate::release_slots::slots(word);
        let gates=crate::wake_simulator::release(w,c,g);
        (next,row,gates.0,gates.1)
    }
}
pub open spec fn query(owner:Address,cmd:crate::recipient_probes::Cmd)->Probe {
    use crate::recipient_probes::Cmd;
    match cmd {
        Cmd::Count=>Probe::Count(owner),Cmd::Ready=>Probe::Ready(owner),
        Cmd::Read(n)=>Probe::Read(Some((owner,n))),
    }
}
pub open spec fn rows(owner:Address,cmd:crate::recipient_probes::Cmd,reply:crate::recipient_probes::Reply)
    ->Seq<j::PrivateReply> {
    use crate::recipient_probes::{Cmd,Reply};
    use crate::write_skew::Observation;
    match reply {
        Reply::Count(n)=>crate::write_continuation::report(owner,Observation::Count(n)),
        Reply::Ready(a,b)=>crate::write_continuation::report(owner,Observation::Ready(a,b)),
        Reply::Again=>seq![],
        Reply::Data(d)=>if d.len()==0 && cmd is Read && cmd->Read_0>0 {
            seq![j::PrivateReply{address:(owner.attempt,owner.context),reply:j::Reply::Closed}]
        } else {seq![crate::addressed::reply(owner,d)]},
    }
}

pub open spec fn aligned(owner:Address,s:st::Output,d:Seq<u8>,used:nat,k:nat,page:nat,slots:nat)->bool {
    &&& st::valid(s,page,slots,d) && st::custody(owner,s,d)
    &&& used<=d.len() && k<=2 && s.reader.closed==(k==2) && s.sent==(k>0)
    &&& if k==0 {used==0 && s.held==Some(d) && s.reader.layout.len()==0 && s.reader.data.len()==0}
        else {s.reader.data==d.skip(used as int)}
}

// One actual inherited ideal-game invocation, including its public publisher
// and addressed private port. The prior successful record is in custody.
pub proof fn wake_step<S,A,C,P>(owner:Address,page:nat,slots:nat,d:Seq<u8>,used:nat,
    private:dep::ProtectedResult,net:PublicWake<S,A,C,P>,s:S,out:st::Output,word:nat,
    last:nat,cmd:crate::recipient_probes::Cmd,act:A,coin:C,done:bool,resolve:bool)
    requires word<16777216,last<=net(s,act,coin).2,
        aligned(owner,out,d,used,crate::recipient_probes::phase(crate::release_slots::slots(word).0+1,
            crate::release_slots::slots(word).1+1026,crate::wake_simulator::completed(last)),page,slots),
    ensures ({
        let (next,row,g)=net(s,act,coin);let (w,c)=crate::release_slots::slots(word);
        let k=crate::recipient_probes::phase(w+1,c+1026,crate::wake_simulator::completed(g));
        let reply=crate::recipient_probes::result(d,used,k,cmd);
        let world=ideal(owner,page,slots,private,wake_backend(word,net));
        let (after,visible,private_rows)=world((dep::Phase::Resolved(o::State::Answer(out)),s),
            query(owner,cmd),act,((resolve,done),coin));
        &&& visible==row && after.1==next && private_rows==rows(owner,cmd,reply)
        &&& match after.0 {
            dep::Phase::Resolved(o::State::Answer(y))=>
                aligned(owner,y,d,used+crate::recipient_probes::consumed(reply),k,page,slots),
            _=>false,
        }
    }),
{
    use crate::recipient_probes as p;
    let (w,c)=crate::release_slots::slots(word);
    let g=net(s,act,coin).2;
    let k=p::phase(w+1,c+1026,crate::wake_simulator::completed(g));
    let old=p::phase(w+1,c+1026,crate::wake_simulator::completed(last));
    let staged=st::collect(owner,out,done);
    let gates=crate::wake_simulator::release(w,c,g);
    let (queued,_)=st::prepare(staged,page,slots,gates.0);
    let (y,private_rows)=st::deliver(owner,staged,page,slots,gates.0,gates.1,query(owner,cmd));
    st::transition(owner,out,page,slots,d,done,gates.0,gates.1,query(owner,cmd));
    assert(queued.sent==(k>0));
    let closed=r::Reader{closed:k==2,..queued.reader};
    if old==0 && k>0 {assert(queued.reader.data =~= d.skip(used as int));}
    if old==0 && k==0 {assert(queued.reader.data =~= Seq::<u8>::empty());}
    if queued.sent && !out.sent {
        crate::pipe_pages::append_shape(staged.reader.layout,page,slots,d.len());
    }
    assert(r::valid(closed,page,slots));
    let got=p::result(d,used,k,cmd);
    match cmd {
        p::Cmd::Read(n)=>{
            r::consuming_read(owner,d,used,k,n);
            if got is Data {
                let len=got->Data_0.len();
                if k>0 {assert(d.skip(used as int).skip(len as int) =~= d.skip((used+len) as int));}
            }
        }
        _=>{r::timed_metadata(owner,closed,d,used,k,page,slots);}
    }
    assert(private_rows==rows(owner,cmd,got));
    assert(aligned(owner,y,d,used+p::consumed(got),k,page,slots));
}
}

verus! {
pub open spec fn read_reply(cmd:crate::recipient_probes::Cmd,raw:Seq<j::PrivateReply>)
    ->crate::recipient_probes::Reply {
    use crate::recipient_probes::{Cmd,Reply};
    if raw.len()==0 {Reply::Again} else {match raw[0].reply {
        j::Reply::Closed=>Reply::Data(Seq::empty()),
        j::Reply::Record(b)=>match cmd {
            Cmd::Count=>Reply::Count(vstd::bytes::spec_u32_from_le_bytes(b) as nat),
            Cmd::Ready=>Reply::Ready(b[0]==1 || b[0]==17,b[0]==16 || b[0]==17),
            Cmd::Read(_)=>Reply::Data(b),
        },
        _=>Reply::Again,
    }}
}
proof fn decode_return(owner:Address,data:Seq<u8>,used:nat,k:nat,cmd:crate::recipient_probes::Cmd)
    requires used<=data.len()<=i32::MAX,k<=2,
    ensures ({
        let got=crate::recipient_probes::result(data,used,k,cmd);
        read_reply(cmd,rows(owner,cmd,got))==got
    }),
{
    let got=crate::recipient_probes::result(data,used,k,cmd);
    vstd::bytes::lemma_auto_spec_u32_to_from_le_bytes();
    match cmd {
        crate::recipient_probes::Cmd::Count=>{
            let n=if k==0 {0nat} else {(data.len()-used) as nat};
            assert(n as u32 as nat==n);
            assert(vstd::bytes::spec_u32_to_le_bytes(n as u32).len()==4);
            assert(vstd::bytes::spec_u32_from_le_bytes(vstd::bytes::spec_u32_to_le_bytes(n as u32))==n as u32);
        }
        crate::recipient_probes::Cmd::Ready=>{
            let b=rows(owner,cmd,got)[0].reply->Record_0;
            assert(b.len()==1);
            assert(read_reply(cmd,rows(owner,cmd,got))==got);
        }
        crate::recipient_probes::Cmd::Read(_)=>{
            if got is Data && got->Data_0.len()==0 {assert(got->Data_0 =~= Seq::<u8>::empty());}
            assert(read_reply(cmd,rows(owner,cmd,got))==got);
        }
    }
}
pub open spec fn input_clock()->PublicWake<(),nat,(),nat> { |s:(),g:nat,coin:()| ((),g,g) }

// Supply public wake actions at the application port. The environment
// advances on decoded port rows, rather than predicting its own replies.
pub open spec fn port_run<S>(owner:Address,page:nat,capacity:nat,private:dep::ProtectedResult,
    word:nat,driver:crate::adaptive_dispatch::Driver<S>,s:S,phase:dep::Phase,n:nat)->S
    decreases n,
{
    if n==0 {s} else {match (driver.next)(s) {
        None=>s,Some((g,cmd))=>{
            let world=ideal(owner,page,capacity,private,wake_backend(word,input_clock()));
            let (after,_,raw)=world((phase,()),query(owner,cmd),g,((false,false),()));
            port_run(owner,page,capacity,private,word,driver,(driver.receive)(s,read_reply(cmd,raw)),after.0,(n-1) as nat)
        }
    }}
}
pub proof fn port_refines<S>(owner:Address,page:nat,capacity:nat,private:dep::ProtectedResult,
    word:nat,driver:crate::adaptive_dispatch::Driver<S>,t:crate::wake_simulator::Private<S>,out:st::Output,
    d:Seq<u8>,last:nat,n:nat)
    requires word<16777216,(t.w,t.c)==crate::release_slots::slots(word),crate::wake_simulator::ordered(driver),
        (driver.next)(t.state).is_some()==>(driver.next)(t.state).unwrap().0>=last,d.len()<=i32::MAX,
        aligned(owner,out,d,t.used,crate::recipient_probes::phase(t.w+1,t.c+1026,crate::wake_simulator::completed(last)),page,capacity),
    ensures port_run(owner,page,capacity,private,word,driver,t.state,dep::Phase::Resolved(o::State::Answer(out)),n)==
        crate::wake_order::finish(crate::wake_simulator::source(driver,d),t,n).state,
    decreases n,
{
    if n>0 {
        if let Some((g,cmd))=(driver.next)(t.state) {
            let world=ideal(owner,page,capacity,private,wake_backend(word,input_clock()));
            let (after,_,raw)=world((dep::Phase::Resolved(o::State::Answer(out)),()),query(owner,cmd),g,((false,false),()));
            wake_step(owner,page,capacity,d,t.used,private,input_clock(),(),out,word,last,cmd,g,(),false,false);
            let k=crate::recipient_probes::phase(t.w+1,t.c+1026,crate::wake_simulator::completed(g));
            decode_return(owner,d,t.used,k,cmd);
            let got=crate::recipient_probes::result(d,t.used,k,cmd);
            let src=crate::wake_simulator::source(driver,d);let next=(src.advance)(t);
            assert(got==read_reply(cmd,raw));
            assert(match ((driver.next)(t.state),(driver.next)((driver.receive)(t.state,got))) {
                (Some((a,_)),Some((b,_)))=>a<=b,_=>true,
            });
            match after.0 {
                dep::Phase::Resolved(o::State::Answer(y))=>
                    port_refines(owner,page,capacity,private,word,driver,next,y,d,g,(n-1) as nat),
                _=>{},
            }
        }
    }
}
}

verus! {
pub proof fn staged_comparison<L,S,V>(owner:Address,page:nat,capacity:nat,private:dep::ProtectedResult,
    out:st::Output,d:Seq<u8>,ls:crate::wake_order::Source<L,S>,lt:crate::adaptive_dispatch::Full<L>,
    driver:crate::adaptive_dispatch::Driver<S>,initial:S,n:nat,view:spec_fn(nat,nat,S)->V,test:spec_fn(V)->bool,
    spare:nat)
    requires spare<16,aligned(owner,out,d,0,0,page,capacity),d.len()<=i32::MAX,crate::wake_simulator::ordered(driver),
    ensures ({
        let domain=crate::release_slots::domain();
        let bad=|w:nat,c:nat| (ls.project)(lt(w,c))!=initial ||
            crate::wake_order::deviation(ls,driver,lt(w,c),d,0,0,w+1,c+1026,n);
        let cost=crate::release_jitter::count(domain,bad)+2048*n;
        let actual=crate::release_jitter::count(domain,|w:nat,c:nat|
            test(view(w,c,(ls.project)(crate::wake_order::finish(ls,lt(w,c),n)))));
        let ideal=crate::release_jitter::count(domain,|w:nat,c:nat|
            test(view(w,c,port_run(owner,page,capacity,private,crate::release_slots::pack(spare,w,c),
                driver,initial,dep::Phase::Resolved(o::State::Answer(out)),n))));
        &&& actual<=ideal+cost && ideal<=actual+cost
    }),
{
    use crate::{wake_simulator as sim,release_slots as slots,wake_order as ord};
    sim::compare(ls,lt,driver,initial,d,n,view,test);
    let src=sim::source(driver,d);
    let abstract_vote=|w:nat,c:nat| test(view(w,c,ord::finish(src,sim::seed(initial)(w,c),n).state));
    let port_vote=|w:nat,c:nat| test(view(w,c,port_run(owner,page,capacity,private,slots::pack(spare,w,c),
        driver,initial,dep::Phase::Resolved(o::State::Answer(out)),n)));
    assert forall|w:nat,c:nat| w<1024 && c<1024 implies (#[trigger] port_vote(w,c))==abstract_vote(w,c) by {
        let word=slots::pack(spare,w,c);slots::decode(0,spare,w,c);
        port_refines(owner,page,capacity,private,word,driver,sim::seed(initial)(w,c),out,d,0,n);
    }
    crate::recipient_schedule::grid_order(0,1024,slots::domain().close,port_vote,abstract_vote);
    crate::recipient_schedule::grid_order(0,1024,slots::domain().close,abstract_vote,port_vote);
}
}

verus! {
pub open spec fn clock_port<S>(owner:Address,page:nat,capacity:nat,private:dep::ProtectedResult,
    out:st::Output,spare:nat,eof:nat,clock:crate::adaptive_dispatch::Driver<S>,initial:S,n:nat)
    ->crate::adaptive_dispatch::Full<S> {
    |w:nat,c:nat| port_run(owner,page,capacity,private,crate::release_slots::pack(spare,w,c),
        crate::clock_simulator::driver(eof,clock),initial,dep::Phase::Resolved(o::State::Answer(out)),n)
}
pub proof fn clock_port_refines<S>(owner:Address,page:nat,capacity:nat,private:dep::ProtectedResult,
    out:st::Output,d:Seq<u8>,spare:nat,eof:nat,clock:crate::adaptive_dispatch::Driver<S>,initial:S,n:nat,w:nat,c:nat)
    requires spare<16,w<1024,c<1024,aligned(owner,out,d,0,0,page,capacity),d.len()<=i32::MAX,
        crate::wake_simulator::ordered(clock),
    ensures ({
        let sim=clock_port(owner,page,capacity,private,out,spare,eof,clock,initial,n);
        let (wt,ct)=crate::clock_simulator::dispatch(eof,w,c);
        sim(w,c)==crate::adaptive_dispatch::drive(clock,initial,d,0,0,wt,ct,n)
    }),
{
    use crate::{clock_simulator as cs,release_slots as slots,wake_simulator as sim};
    let mapped=cs::driver(eof,clock);cs::ordered(eof,clock);
    let word=slots::pack(spare,w,c);slots::decode(0,spare,w,c);
    let t=sim::seed(initial)(w,c);
    port_refines(owner,page,capacity,private,word,mapped,t,out,d,0,n);
    cs::physical(clock,t,d,eof,0,n);
}

pub proof fn clock_comparison<S,V>(owner:Address,page:nat,capacity:nat,private:dep::ProtectedResult,
    out:st::Output,d:Seq<u8>,spare:nat,eof:nat,clock:crate::adaptive_dispatch::Driver<S>,initial:S,n:nat,
    times:crate::adaptive_dispatch::Delay,actual:crate::adaptive_dispatch::Full<V>,
    view:spec_fn(S)->V,test:spec_fn(V)->bool,dw:nat,dc:nat)
    requires spare<16,aligned(owner,out,d,0,0,page,capacity),d.len()<=i32::MAX,
        crate::wake_simulator::ordered(clock),dw>=125000,dc>=125000,
    ensures ({
        let domain=crate::release_slots::domain();let port=clock_port(owner,page,capacity,private,out,spare,eof,clock,initial,n);
        let bad=|w:nat,c:nat| {
            let (u,v)=times(w,c);
            ||| !crate::adaptive_dispatch::on_time(crate::release_slots::at(eof+1000000000,w),
                crate::release_slots::at(eof+1400000000,c),(u,v),dw,dc)
            ||| actual(w,c)!=view(crate::adaptive_dispatch::drive(clock,initial,d,0,0,u,v,n))
        };
        let cost=crate::release_jitter::count(domain,bad)+n*(crate::release_slots::bins(dw)+crate::release_slots::bins(dc))*1024;
        let x=crate::release_jitter::count(domain,|w:nat,c:nat| test(actual(w,c)));
        let y=crate::release_jitter::count(domain,|w:nat,c:nat| test(view(port(w,c))));
        &&& x<=y+cost && y<=x+cost
    }),
{
    use crate::{release_slots as slots,clock_simulator as cs,adaptive_dispatch as a};
    let domain=slots::domain();let port=clock_port(owner,page,capacity,private,out,spare,eof,clock,initial,n);
    let ideal_view=|w:nat,c:nat| view(port(w,c));
    let arms=a::Arms{left:times,right:|w:nat,c:nat| cs::dispatch(eof,w,c)};
    let bad=|w:nat,c:nat| {
        let (u,v)=times(w,c);
        !a::on_time(slots::at(eof+1000000000,w),slots::at(eof+1400000000,c),(u,v),dw,dc) ||
        actual(w,c)!=view(a::drive(clock,initial,d,0,0,u,v,n))
    };
    let residual=slots::residual(eof,clock,initial,d,n,arms,actual,ideal_view,view,dw,dc);
    assert forall|w:nat,c:nat| w<1024 && c<1024 && #[trigger] residual(w,c) implies bad(w,c) by {
        clock_port_refines(owner,page,capacity,private,out,d,spare,eof,clock,initial,n,w,c);
    }
    crate::recipient_schedule::grid_order(0,1024,domain.close,residual,bad);
    slots::full_views(eof,clock,initial,d,n,arms,actual,ideal_view,view,test,dw,dc);
    assert((|w:nat,c:nat| test(ideal_view(w,c))) =~= (|w:nat,c:nat| test(view(port(w,c)))));
    assert(n*(slots::bins(dw)+slots::bins(dc))*1024==
        n*slots::bins(dw)*1024+1024*(n*slots::bins(dc))) by(nonlinear_arith);
}
}

verus! {
pub proof fn guarded_port<L,S,V>(owner:Address,page:nat,capacity:nat,private:dep::ProtectedResult,
    out:st::Output,d:Seq<u8>,spare:nat,eof:nat,clock:crate::adaptive_dispatch::Driver<S>,initial:S,n:nat,
    ls:crate::wake_order::Source<L,S>,lt:crate::adaptive_dispatch::Full<L>,bracket:crate::clock_simulator::Bracket<L>,
    times:crate::adaptive_dispatch::Delay,view:spec_fn(nat,nat,S)->V,test:spec_fn(V)->bool,dw:nat,dc:nat)
    requires spare<16,aligned(owner,out,d,0,0,page,capacity),d.len()<=i32::MAX,
        crate::wake_simulator::ordered(clock),dw>=125000,dc>=125000,
    ensures ({
        let domain=crate::release_slots::domain();let port=clock_port(owner,page,capacity,private,out,spare,eof,clock,initial,n);
        let bad=|w:nat,c:nat| {
            ||| (ls.project)(lt(w,c))!=initial
            ||| !crate::adaptive_dispatch::on_time(crate::release_slots::at(eof+1000000000,w),
                crate::release_slots::at(eof+1400000000,c),times(w,c),dw,dc)
            ||| crate::clock_simulator::failed(ls,lt(w,c),clock,bracket,eof,times(w,c),d,0,dw,dc,n)
        };
        let cost=crate::release_jitter::count(domain,bad);
        let x=crate::release_jitter::count(domain,|w:nat,c:nat| test(view(w,c,(ls.project)(crate::wake_order::finish(ls,lt(w,c),n)))));
        let y=crate::release_jitter::count(domain,|w:nat,c:nat| test(view(w,c,port(w,c))));
        &&& x<=y+cost && y<=x+cost
    }),
{
    use crate::{clock_simulator as cs,wake_simulator as sim,release_slots as slots,release_jitter as j,
        adaptive_dispatch as a,wake_order as ord};
    let domain=slots::domain();let port=clock_port(owner,page,capacity,private,out,spare,eof,clock,initial,n);
    let l=|w:nat,c:nat| test(view(w,c,(ls.project)(ord::finish(ls,lt(w,c),n))));
    let r=|w:nat,c:nat| test(view(w,c,port(w,c)));
    let diff=|w:nat,c:nat| l(w,c)!=r(w,c);
    let bad=|w:nat,c:nat| {
        ||| (ls.project)(lt(w,c))!=initial
        ||| !a::on_time(slots::at(eof+1000000000,w),slots::at(eof+1400000000,c),times(w,c),dw,dc)
        ||| cs::failed(ls,lt(w,c),clock,bracket,eof,times(w,c),d,0,dw,dc,n)
    };
    cs::ordered(eof,clock);
    assert forall|w:nat,c:nat| w<1024 && c<1024 && #[trigger] diff(w,c) implies bad(w,c) by {
        if !bad(w,c) {
            let z=sim::seed(initial)(w,c);
            cs::bracket_match(ls,lt(w,c),clock,bracket,eof,times(w,c),d,z,dw,dc,n);
            slots::decode(0,spare,w,c);
            port_refines(owner,page,capacity,private,slots::pack(spare,w,c),cs::driver(eof,clock),z,out,d,0,n);
        }
    }
    assert(j::shared(domain,domain)==domain);j::padded(domain,domain,l,r,diff);
    crate::recipient_schedule::grid_order(0,1024,domain.close,diff,bad);
}
}

verus! {
pub proof fn public_clock_history(owner:Address,page:nat,capacity:nat,private:dep::ProtectedResult,
    out:st::Output,d:Seq<u8>,spare:nat,eof:nat,x:nat,y:nat,z:nat,w:nat,c:nat)
    requires spare<16,w<1024,c<1024,aligned(owner,out,d,0,0,page,capacity),0<d.len()<=i32::MAX,x<=y,x<=z,
    ensures ({
        let (wt,ct)=crate::clock_simulator::dispatch(eof,w,c);
        clock_port(owner,page,capacity,private,out,spare,eof,crate::clock_simulator::policy(x,y,z),
            crate::clock_simulator::ProbeState::First,2)(w,c)==
            crate::clock_simulator::ProbeState::Done(crate::clock_simulator::decision(wt,ct,x,y,z))
    }),
{
    use crate::clock_simulator as cs;
    let (wt,ct)=cs::dispatch(eof,w,c);cs::policy_trace(x,y,z,wt,ct,d);
    clock_port_refines(owner,page,capacity,private,out,d,spare,eof,cs::policy(x,y,z),cs::ProbeState::First,2,w,c);
}
}
