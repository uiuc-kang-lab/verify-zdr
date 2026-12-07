//! A retained write descriptor isolates pipe hangup from early native exit.
use crate::{addressed::Address,joint as j,reader_tail as r,write_skew as skew};
use vstd::prelude::*;

verus! {

// The second and third fields indicate retirement of all application writers
// and release of the retained descriptor, respectively. Both are irreversible.
pub type Tick<C> = (C,bool,bool);
pub struct Held { pub reader:r::Reader, pub retired:bool, pub released:bool }

pub open spec fn world<S,A,C,P>(owner:Address,net:skew::Public<S,A,C,P>)
    ->j::World<(S,Held),Tick<C>,P,skew::Probe,A> {
    |s:(S,Held),req:skew::Probe,action:A,t:Tick<C>| {
        let (next,public)=net(s.0,action,t.0);
        let retired=s.1.retired || t.1;
        let released=s.1.released || t.2;
        let (reader,private)=r::step(owner,s.1.reader,retired && released,req);
        ((next,Held{reader,retired,released}),public,private)
    }
}

// The ideal close receives only the common public backend tape and holder
// release events. It has no application-exit signal or private read history.
pub open spec fn ideal_tape<C>(t:Seq<Tick<C>>)->Seq<(C,bool)> {
    t.map_values(|x:Tick<C>| (x.0,x.2))
}

pub open spec fn exposed<S,A,C,P>(owner:Address,net:skew::Public<S,A,C,P>,
    env:j::Env<P,skew::Probe>,host:j::Host<P,A>,s:(S,Held),h:j::History<P>,t:Seq<Tick<C>>)->bool
    decreases t.len(),
{
    if t.len()==0 || env(h).is_none() {false} else {
        let cmd=env(h).unwrap();
        let (next,row)=j::advance(world(owner,net),host,s,h,cmd,t[0]);
        (next.1.released && !next.1.retired && r::samples_close(owner,s.1.reader.data.len(),cmd.0))
            || exposed(owner,net,env,host,next,h.push(row),t.skip(1))
    }
}

pub proof fn exact<S,A,C,P>(owner:Address,net:skew::Public<S,A,C,P>,
    env:j::Env<P,skew::Probe>,host:j::Host<P,A>,s:(S,Held),ideal:r::Reader,
    page:nat,slots:nat,h:j::History<P>,t:Seq<Tick<C>>)
    requires r::valid(s.1.reader,page,slots),r::valid(ideal,page,slots),s.1.reader.data==ideal.data,
        s.1.reader.closed==(s.1.retired && s.1.released),ideal.closed==s.1.released,
    ensures ({
        let actual=j::run(world(owner,net),env,host,s,h,t);
        let sim=j::run(r::world(owner,net),env,host,(s.0,ideal),h,ideal_tape(t));
        (actual!=sim)==exposed(owner,net,env,host,s,h,t)
    }),
    decreases t.len(),
{
    let w=world(owner,net);
    let v=r::world(owner,net);
    let it=ideal_tape(t);
    j::exact_first(w,v,env,host,s,(s.0,ideal),h,t,it);
    if t.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        assert(it.skip(1) =~= ideal_tape(t.skip(1)));
        let (a,x)=j::advance(w,host,s,h,cmd,t[0]);
        let (b,y)=j::advance(v,host,(s.0,ideal),h,cmd,it[0]);
        r::same_bytes(owner,s.1.reader,ideal,page,slots,a.1.retired && a.1.released,t[0].2,cmd.0);
        if x==y {
            exact(owner,net,env,host,a,b.1,page,slots,h.push(x),t.skip(1));
            j::exact_first(w,v,env,host,a,b,h.push(x),t.skip(1),it.skip(1));
        }
    }
}
}

verus! {
// This bound can be estimated without the recipient's private probe
// history. It includes late retirement even if the run stops early.
pub open spec fn late<C>(retired:bool,released:bool,t:Seq<Tick<C>>)->bool
    decreases t.len(),
{
    if t.len()==0 {false} else {
        let done=retired || t[0].1;
        let open_gate=released || t[0].2;
        (open_gate && !done) || late(done,open_gate,t.skip(1))
    }
}

pub proof fn late_only<S,A,C,P>(owner:Address,net:skew::Public<S,A,C,P>,env:j::Env<P,skew::Probe>,
    host:j::Host<P,A>,s:(S,Held),h:j::History<P>,t:Seq<Tick<C>>)
    ensures exposed(owner,net,env,host,s,h,t) ==> late(s.1.retired,s.1.released,t),
    decreases t.len(),
{
    if t.len()>0 && env(h).is_some() {
        let (next,row)=j::advance(world(owner,net),host,s,h,env(h).unwrap(),t[0]);
        late_only(owner,net,env,host,next,h.push(row),t.skip(1));
    }
}

#[verifier::reject_recursive_types(S)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(P)]
pub struct Trial<S,A,C,P> {
    pub env:j::Env<P,skew::Probe>, pub host:j::Host<P,A>, pub test:j::Test<P>,
    pub state:(S,Held), pub ideal:r::Reader, pub history:j::History<P>, pub tape:Seq<Tick<C>>,
}

pub open spec fn qualified<S,A,C,P>(x:Trial<S,A,C,P>,page:nat,slots:nat)->bool {
    let s=x.state.1;
    r::valid(s.reader,page,slots) && r::valid(x.ideal,page,slots) && s.reader.data==x.ideal.data &&
        s.reader.closed==(s.retired && s.released) && x.ideal.closed==s.released
}

pub proof fn acceptance<S,A,C,P>(owner:Address,net:skew::Public<S,A,C,P>,page:nat,slots:nat,
    rows:Seq<(Trial<S,A,C,P>,nat)>)
    requires forall|i:int| 0<=i<rows.len() ==> qualified((#[trigger] rows[i]).0,page,slots),
    ensures ({
        let a=|x:Trial<S,A,C,P>| if (x.test)(j::run(world(owner,net),x.env,x.host,x.state,x.history,x.tape))
            {1nat} else {0};
        let b=|x:Trial<S,A,C,P>| if (x.test)(j::run(r::world(owner,net),x.env,x.host,
            (x.state.0,x.ideal),x.history,ideal_tape(x.tape))) {1nat} else {0};
        let e=|x:Trial<S,A,C,P>| if exposed(owner,net,x.env,x.host,x.state,x.history,x.tape) {1nat} else {0};
        let l=|x:Trial<S,A,C,P>| if late(x.state.1.retired,x.state.1.released,x.tape) {1nat} else {0};
        let wa=crate::write_continuation::weighted(rows,a);
        let wb=crate::write_continuation::weighted(rows,b);
        let we=crate::write_continuation::weighted(rows,e);
        &&& wa<=wb+we && wb<=wa+we && we<=crate::write_continuation::weighted(rows,l)
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let (x,w)=rows[0];
        exact(owner,net,x.env,x.host,x.state,x.ideal,page,slots,x.history,x.tape);
        late_only(owner,net,x.env,x.host,x.state,x.history,x.tape);
        let a=if (x.test)(j::run(world(owner,net),x.env,x.host,x.state,x.history,x.tape)) {1nat} else {0};
        let b=if (x.test)(j::run(r::world(owner,net),x.env,x.host,(x.state.0,x.ideal),
            x.history,ideal_tape(x.tape))) {1nat} else {0};
        let e=if exposed(owner,net,x.env,x.host,x.state,x.history,x.tape) {1nat} else {0};
        let l=if late(x.state.1.retired,x.state.1.released,x.tape) {1nat} else {0};
        assert(w*a<=w*b+w*e && w*b<=w*a+w*e && w*e<=w*l) by(nonlinear_arith)
            requires a<=b+e,b<=a+e,e<=l,w>=0;
        let rest=rows.drop_first();
        assert forall|i:int| 0<=i<rest.len() implies qualified((#[trigger] rest[i]).0,page,slots)
            by {assert(rest[i]==rows[i+1]);}
        acceptance(owner,net,page,slots,rest);
    }
}
}

verus! {
// A dispatcher samples a public clock at its actual opportunities. It can
// miss the requested deadline. The first sample at or past target releases
// the descriptor, and earlier retirement alone cannot start this timer.
pub open spec fn clock_ticks<C>(public:Seq<(C,nat)>,retire:Seq<bool>,target:nat)->Seq<Tick<C>> {
    public.map(|i:int,x:(C,nat)| (x.0,retire[i],x.1>=target))
}

pub proof fn deadline<S,A,C,P>(owner:Address,net:skew::Public<S,A,C,P>,env:j::Env<P,skew::Probe>,
    host:j::Host<P,A>,s:(S,Held),ideal:r::Reader,page:nat,slots:nat,h:j::History<P>,
    public:Seq<(C,nat)>,retire:Seq<bool>,target:nat)
    requires public.len()==retire.len(),r::valid(s.1.reader,page,slots),r::valid(ideal,page,slots),
        s.1.reader.data==ideal.data,s.1.reader.closed==(s.1.retired && s.1.released),ideal.closed==s.1.released,
    ensures ({
        let ticks=clock_ticks(public,retire,target);
        let schedule=public.map_values(|x:(C,nat)| (x.0,x.1>=target));
        let a=j::run(world(owner,net),env,host,s,h,ticks);
        let b=j::run(r::world(owner,net),env,host,(s.0,ideal),h,schedule);
        &&& (a!=b)==exposed(owner,net,env,host,s,h,ticks)
        &&& a!=b ==> late(s.1.retired,s.1.released,ticks)
    }),
{
    let t=clock_ticks(public,retire,target);
    assert(ideal_tape(t) =~= public.map_values(|x:(C,nat)| (x.0,x.1>=target)));
    exact(owner,net,env,host,s,ideal,page,slots,h,t);
    late_only(owner,net,env,host,s,h,t);
}
}
