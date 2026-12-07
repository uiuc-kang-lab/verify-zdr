//! Compare a deployed stopped experiment to the addressed online fixed-sender candidate.
use vstd::prelude::*;
use confined_boundary::effects::Hash;
use crate::{actors as a,dynamic_retry as retry,exhausted_application as exhausted,failed,hybrid as h,
    frame_backend as frames,ideal_sender as sender,interleaved as i,joint_law as law,mixed_application as mixed,normalized,prices,queue_game as queue,stops,timed as t};
use roster::{noise,support,traffic,two,workers as w};
verus! {
pub open spec fn candidate<N:noise::Primitives,D:Hash,B,C>(s:h::Roster,z:i::Setup<B,C>,q:queue::State<()>,backend:B,
    tape:Seq<C>,fuel:nat)->spec_fn(w::Rows)->a::Full{
    |u:w::Rows|{
        let epochs=sender::retained_epochs(h::channels::<N>(s,u,false));
        sender::run::<D,B,C>(epochs,z,i::initial(z,q,backend,tape),fuel).history
    }
}
pub proof fn score<N:noise::Primitives,D:Hash,B,C>(s:h::Roster,z:i::Setup<B,C>,q:queue::State<()>,backend:B,tape:Seq<C>,fuel:nat)
    ensures w::integrate(h::laws(s),retry::ballot(z.config,z.observer,candidate::<N,D,B,C>(s,z,q,backend,tape,fuel)))==
        h::score::<N,_>(s,seq![],i::driver::<D,B,C>(z),i::initial(z,q,backend,tape),fuel,false),
{
    let candidate=candidate::<N,D,B,C>(s,z,q,backend,tape,fuel);
    let init=i::initial(z,q,backend,tape);let drv=i::driver::<D,B,C>(z);
    let ballot=retry::ballot(z.config,z.observer,candidate);
    let hyb=|u:w::Rows|h::vote(h::channels::<N>(s,u,false)+seq![],drv,init,fuel);
    assert(ballot =~= hyb) by{
        assert forall|u:w::Rows| #[trigger] ballot(u)==hyb(u) by{
            sender::alt::<N>(s,u);let cs=h::channels::<N>(s,u,false);
            assert(cs+seq![] =~= cs);
            sender::every_cut::<D,B,C>(cs,z,init,fuel);i::stopped::<D,B,C>(cs,z,q,backend,tape,fuel);
        }
    }
}
proof fn law_size(s:h::Roster) ensures h::laws(s).len()==s.len() decreases s.len(){if s.len()>0{law_size(s.drop_last());}}
pub proof fn application<N:noise::Primitives,D:Hash,S,K,T,L,B,BR,BI,C>(
    s:h::Roster,z:i::Setup<B,C>,q:queue::State<()>,backend:B,tape:Seq<C>,fuel:nat,horizon:nat,
    deployed:mixed::World<(S,a::System<BR>),K>,x:t::Outside<(S,a::System<BR>),K>,on_exhaustion:mixed::World<(T,a::System<BI>),L>,
    plan:law::Plans,real_base:S,ideal_base:T,after_real:failed::Continuation<BR,K>,
    after_ideal:failed::Continuation<BI,L>,d:nat,caps:Seq<nat>)
    requires retry::registered(s,z),d>0,two::scale()>0,law::admissible(h::laws(s),plan),
        forall|u:w::Rows|h::supported(s,u) ==> #[trigger] (x.state)(u).1.1==a::initial(z.config),{
        let driver=i::driver::<D,B,C>(z);let init=i::initial(z,q,backend,tape);
        &&& h::valid::<N,_>(s,seq![],driver,init,fuel)
        &&& normalized::priced::<N,_>(s,seq![],driver,init,fuel,d,caps)
    },
    ensures ({
        let ws=h::laws(s);let c=z.config;let obs=z.observer;let protocol=a::protocol(c,obs);

        let l=|u:w::Rows|retry::exterior(deployed,x,c,obs,z.idx.len(),horizon,u);
        let r=candidate::<N,D,B,C>(s,z,q,backend,tape,fuel);
        let lf=mixed::failure(deployed,protocol,z.idx.len(),failed::producer(real_base,c,ws,after_real));
        let rf=mixed::failure(on_exhaustion,protocol,z.idx.len(),failed::producer(ideal_base,c,ws,after_ideal));
        let loss=w::integrate(ws,retry::gaps::<N,D,B,C>(s,z,q,backend,tape,fuel,true,l));
        let f=exhausted::charged(ws,plan,lf,rf);let copies=law::scale(ws,plan);let mass=support::mass(ws);
        &&& caps.len()==s.len() && law::all(ws,plan)==copies*mass+law::failed(ws,plan) && f<=law::failed(ws,plan)
        &&& forall|u:stops::Tape,v:stops::Tape|#[trigger] crate::exhaustion::agrees(ws,u,v,0) ==> lf(u)==lf(v) && rf(u)==rf(v)
        &&& d*traffic::dist(retry::accepted(ws,plan,c,obs,l,lf),retry::accepted(ws,plan,c,obs,r,rf))
            <=copies*mass*prices::total(caps)+d*(copies*loss+f)
    }),
{
    hide(h::score);hide(traffic::dist);hide(w::integrate);hide(law::product);hide(stops::tally);
    let ws=h::laws(s);let c=z.config;let obs=z.observer;let protocol=a::protocol(c,obs);

    let l=|u:w::Rows|retry::exterior(deployed,x,c,obs,z.idx.len(),horizon,u);let r=candidate::<N,D,B,C>(s,z,q,backend,tape,fuel);
    let lf=mixed::failure(deployed,protocol,z.idx.len(),failed::producer(real_base,c,ws,after_real));
    let rf=mixed::failure(on_exhaustion,protocol,z.idx.len(),failed::producer(ideal_base,c,ws,after_ideal));
    assert forall|u:stops::Tape,v:stops::Tape|#[trigger] crate::exhaustion::agrees(ws,u,v,0) implies lf(u)==lf(v) && rf(u)==rf(v) by{
        assert(ws.len()==s.len()) by{law_size(s);}
        failed::stopped(real_base,c,ws,after_real,deployed,obs,u,v);
        failed::stopped(ideal_base,c,ws,after_ideal,on_exhaustion,obs,u,v);
    }
    let dv=stops::disagree(lf,rf);let fail=exhausted::charged(ws,plan,lf,rf);
    failed::gates(ws,plan,dv);stops::failure_bound(ws,plan,lf,rf);
    assert((|_:bool,t:stops::Tape|if failed::failure(crate::exhaustion::scan(ws,t,0)).is_some() && dv(t){1nat}else{0nat}) =~=
        (|_:bool,t:stops::Tape|if failed::failure(crate::exhaustion::scan(ws,t,0)).is_some() && lf(t)!=rf(t){1nat}else{0nat}));
    assert(stops::tally(ws,plan,stops::stops(dv))==fail);
    retry::within::<N,D,B,C>(s,z,q,backend,tape,fuel,true,l);score::<N,D,B,C>(s,z,q,backend,tape,fuel);
    let drv=i::driver::<D,B,C>(z);let init=i::initial(z,q,backend,tape);
    normalized::comparison::<N,_>(s,drv,init,fuel,d,caps);
    retry::product(ws,plan,c,obs,l);retry::product(ws,plan,c,obs,r);
    let left=w::integrate(ws,retry::ballot(c,obs,l));let right=w::integrate(ws,retry::ballot(c,obs,r));
    let dl=h::score::<N,_>(s,seq![],drv,init,fuel,true);let dr=h::score::<N,_>(s,seq![],drv,init,fuel,false);
    let lc=w::integrate(ws,retry::gaps::<N,D,B,C>(s,z,q,backend,tape,fuel,true,l));
    
    assert(traffic::dist(right,dr)==0) by{reveal(traffic::dist);}
    retry::numeric(d,law::scale(ws,plan),support::mass(ws),prices::total(caps),left,right,dl,dr,lc,0,
        stops::tally(ws,plan,stops::stops(lf)),stops::tally(ws,plan,stops::stops(rf)),fail);
    law::denominator(ws,plan);law::roster(ws,plan,|u:w::Rows|u,|_:w::Rows|true);
}
pub open spec fn installed<N:noise::Primitives,D:Hash>(s:h::Roster,setup:i::Setup<frames::Tickets,frames::Permit>,
    tape:Seq<frames::Permit>,fuel:nat,u:w::Rows)->i::State<frames::Tickets,frames::Permit>{
    let z=i::backed(setup);let cs=h::channels::<N>(s,u,false);let init=i::initial(z,queue::fresh(()),frames::initial(),tape);
    sender::run::<D,_,_>(sender::retained_epochs(cs),z,init,fuel)
}
// Success shares the sampled epochs, protected handler/queue, scheduler tape, address table,
// and complete observer setup. Exhaustion uses the two separately supplied reached continuations.
pub proof fn fresh_release<N:noise::Primitives,D:Hash,S,K,T,L,BR,BI>(
    s:h::Roster,setup:i::Setup<frames::Tickets,frames::Permit>,tape:Seq<frames::Permit>,fuel:nat,horizon:nat,
    deployed:mixed::World<(S,a::System<BR>),K>,x:t::Outside<(S,a::System<BR>),K>,on_exhaustion:mixed::World<(T,a::System<BI>),L>,
    plan:law::Plans,real_base:S,ideal_base:T,after_real:failed::Continuation<BR,K>,
    after_ideal:failed::Continuation<BI,L>,d:nat,caps:Seq<nat>)
    requires retry::registered(s,setup),d>0,two::scale()>0,law::admissible(h::laws(s),plan),
        forall|u:w::Rows|h::supported(s,u) ==> #[trigger] (x.state)(u).1.1==a::initial(setup.config),{
        let z=i::backed(setup);let q=queue::fresh(());let backend=frames::initial();
        let driver=i::driver::<D,_,_>(z);let init=i::initial(z,q,backend,tape);
        &&& h::valid::<N,_>(s,seq![],driver,init,fuel)
        &&& normalized::priced::<N,_>(s,seq![],driver,init,fuel,d,caps)
    },
    ensures ({
        let z=i::backed(setup);let q=queue::fresh(());let backend=frames::initial();
        let ws=h::laws(s);let c=z.config;let obs=z.observer;let protocol=a::protocol(c,obs);

        let l=|u:w::Rows|retry::exterior(deployed,x,c,obs,z.idx.len(),horizon,u);
        let r=candidate::<N,D,frames::Tickets,frames::Permit>(s,z,q,backend,tape,fuel);
        let lf=mixed::failure(deployed,protocol,z.idx.len(),failed::producer(real_base,c,ws,after_real));
        let rf=mixed::failure(on_exhaustion,protocol,z.idx.len(),failed::producer(ideal_base,c,ws,after_ideal));
        let loss=w::integrate(ws,retry::gaps::<N,D,frames::Tickets,frames::Permit>(s,z,q,backend,tape,fuel,true,l));
        let f=exhausted::charged(ws,plan,lf,rf);let copies=law::scale(ws,plan);let mass=support::mass(ws);
        &&& forall|u:w::Rows|{let end=#[trigger] installed::<N,D>(s,setup,tape,fuel,u);
            !end.inconsistent && end.app.c.len()==end.seats.len() && end.seats.len()==t::launched(end.history)
            && end.history==r(u)}
        &&& caps.len()==s.len() && law::all(ws,plan)==copies*mass+law::failed(ws,plan) && f<=law::failed(ws,plan)
        &&& forall|u:stops::Tape,v:stops::Tape|#[trigger] crate::exhaustion::agrees(ws,u,v,0) ==> lf(u)==lf(v) && rf(u)==rf(v)
        &&& d*traffic::dist(retry::accepted(ws,plan,c,obs,l,lf),retry::accepted(ws,plan,c,obs,r,rf))
            <=copies*mass*prices::total(caps)+d*(copies*loss+f)
    }),
{
    let z=i::backed(setup);let q=queue::fresh(());let b=frames::initial();let init=i::initial(z,q,b,tape);
    application::<N,D,_,_,_,_,_,_,_,_>(s,z,q,b,tape,fuel,horizon,deployed,x,on_exhaustion,plan,real_base,ideal_base,after_real,after_ideal,d,caps);
    assert forall|u:w::Rows|{let v=#[trigger] installed::<N,D>(s,setup,tape,fuel,u);
        !v.inconsistent && v.app.c.len()==v.seats.len() && v.seats.len()==t::launched(v.history)} by{
        sender::alt::<N>(s,u);let cs=h::channels::<N>(s,u,false);
        sender::every_cut::<D,_,_>(cs,z,init,fuel);i::stopped::<D,_,_>(cs,z,q,b,tape,fuel);
        i::clean_stopped::<D>(cs,setup,q,tape,fuel);
    }
}
}
