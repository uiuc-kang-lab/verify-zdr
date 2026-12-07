// Whole-program query and command accounting for the source-checked adaptive setup.
pub mod sequential_budget {
use super::*;
use causal_coin_tree::Tape;
use multi_context::{self as setup, Transcript};
use packet_environment::{self as pe,PacketPort};
use packet_math::Assignment;
use packet_reduction::Reduction;
use public_context::{self as context,Issuer};
use query_driver::{Call,Command,Input,PublicQueue,Snapshot,calls};
use reached_driver::{Row,charged,public_vote};
use retained_packet_driver as kept;
use sequential_driver::{Draw,Reached};
use trial_sampling::Horizon;
use unconditioned_runtime::Gate;

verus! {
pub open spec fn suffix_limit(k:nat,rounds:nat)->nat { if k==0 {0} else {rounds} }
pub open spec fn setup_commands(k:nat)->nat { if k==0 {0} else {2+5*k} }
pub open spec fn setup_limit(ch:Input,k:nat)->nat {
    match ch {Input::Start=>if k>0{1}else{0},Input::Context|Input::Prologue=>k,_=>0}
}
pub open spec fn channel(ch:Input,e:nat,c:nat,k:nat,rounds:nat)->nat {
    let full=query_driver::cap(ch,e,c);
    let finite=setup_limit(ch,k)+suffix_limit(k,rounds);
    if finite<full{finite}else{full}
}
pub open spec fn envelope<L,M,U,A,B,F>(cfg:Reduction<L,M,U,A,B,F>,h:Horizon,k:nat,a:Assignment)->bool {
    &&& a.counts.len()==10
    &&& forall|i:int|0<=i<7 ==> channel(packet_instance::port(i),cfg.e as nat,cfg.c as nat,k,h.rounds)<=#[trigger]a.counts[i]
    &&& forall|i:int|7<=i<10 ==> packet_instance::schedule(cfg,h)[i]==#[trigger]a.counts[i]
}
// The signed expression uses seven traffic channels. Its three replication
// arguments remain the original positive parameters for all addressed slots.
pub proof fn signed_channels<L,M,U,A,B,F>(cfg:Reduction<L,M,U,A,B,F>,h:Horizon,k:nat)
    ensures ({
        let n=suffix_limit(k,h.rounds);
        &&& forall|i:int|0<=i<7 ==> ({
            let ch=#[trigger]packet_instance::port(i);let full=query_driver::cap(ch,cfg.e as nat,cfg.c as nat);
            setup_limit(ch,k)==0 && channel(ch,cfg.e as nat,cfg.c as nat,k,h.rounds)==if n<full{n}else{full}
        })
        &&& packet_instance::schedule(cfg,h)[7]==query_driver::positive(cfg.e as nat)
        &&& packet_instance::schedule(cfg,h)[8]==1
        &&& packet_instance::schedule(cfg,h)[9]==query_driver::positive(query_driver::client_cap(cfg.e as nat,cfg.c as nat))
    }),
{
    assert forall|i:int|0<=i<7 implies setup_limit(#[trigger]packet_instance::port(i),k)==0 by{
        assert(i==0 || i==1 || i==2 || i==3 || i==4 || i==5 || i==6);
    }
}
pub fn signed_caps(e:u64,c:u64,k:u64,rounds:u64)->(v:[u64;10])
    ensures
        forall|i:int|0<=i<7 ==> (#[trigger]v@[i]) as nat==channel(packet_instance::port(i),e as nat,c as nat,k as nat,rounds as nat),
        v[7] as nat==query_driver::positive(e as nat),v[8]==1,
        v[9] as nat==query_driver::positive(query_driver::client_cap(e as nat,c as nat)),
{
    let eligible=if k==0{0}else{rounds};
    let clients=if e==0{0}else{c};
    let initiator=if eligible<clients{eligible}else{clients};
    let responder=if eligible<e{eligible}else{e};
    let epochs=if e==0{1}else{e};
    let sessions=if clients==0{1}else{clients};
    let result=[initiator,initiator,responder,responder,initiator,responder,initiator,epochs,1,sessions];
    assert forall|i:int|0<=i<7 implies (#[trigger]result@[i]) as nat==channel(packet_instance::port(i),e as nat,c as nat,k as nat,rounds as nat) by{
        assert(i==0 || i==1 || i==2 || i==3 || i==4 || i==5 || i==6);
    }
    result
}
proof fn append_count(a:Seq<Call>,b:Seq<Call>,ch:Input)
    ensures calls(a+b,ch)==calls(a,ch)+calls(b,ch),calls(b,ch)<=b.len(),decreases b.len(),
{
    if b.len()==0 {assert(a+b =~= a);}
    else {assert((a+b).drop_last() =~= a+b.drop_last());append_count(a,b.drop_last(),ch);}
}
pub open spec fn traffic(x:Seq<Call>)->nat {
    calls(x,Input::InitiatorReceive)+calls(x,Input::InitiatorSend)+calls(x,Input::InitiatorFirst)+calls(x,Input::InitiatorFinish)
        +calls(x,Input::ResponderReceive)+calls(x,Input::ResponderSend)+calls(x,Input::ResponderFlight)
}
proof fn partition(x:Seq<Call>)
    ensures x.len()==traffic(x)+calls(x,Input::Start)+calls(x,Input::Context)+calls(x,Input::Prologue),
    decreases x.len(),
{
    if x.len()>0{
        partition(x.drop_last());
        match x.last().channel {
            Input::Start|Input::Context|Input::Prologue=>{},
            Input::InitiatorReceive|Input::InitiatorSend|Input::InitiatorFirst|Input::InitiatorFinish=>{},
            Input::ResponderReceive|Input::ResponderSend|Input::ResponderFlight=>{},
        }
    }
}
proof fn scheduled_totals(x:Seq<Call>,e:nat,c:nat)
    requires forall|ch:Input|#[trigger]calls(x,ch)<=query_driver::cap(ch,e,c),
    ensures traffic(x)<=4*query_driver::client_cap(e,c)+3*e,x.len()<=1+4*query_driver::client_cap(e,c)+5*e,
{
    partition(x);
}
pub open spec fn legal(log:Seq<Call>,e:usize,c:usize,k:nat,rounds:nat)->bool {
    exists|cmds:Seq<Command>| #[trigger]unconditioned_packet::replay(Snapshot::empty(e,c),Seq::empty(),cmds).1==log
        && cmds.len()<=setup_commands(k)+suffix_limit(k,rounds)
}
pub open spec fn paid<L,M,U,A,B,F>(cfg:Reduction<L,M,U,A,B,F>,h:Horizon,k:nat,log:Seq<Call>)->bool {
    let clients=query_driver::client_cap(cfg.e as nat,cfg.c as nat);
    &&& legal(log,cfg.e,cfg.c,k,h.rounds)
    &&& traffic(log)<=suffix_limit(k,h.rounds) && traffic(log)<=4*clients+3*cfg.e
    &&& log.len()<=1+4*clients+5*cfg.e
    &&& log.len()<=setup::reserve(k)+suffix_limit(k,h.rounds)
    &&& forall|ch:Input|#[trigger]calls(log,ch)<=channel(ch,cfg.e as nat,cfg.c as nat,k,h.rounds)
    &&& forall|budget:Assignment|envelope(cfg,h,k,budget) ==> #[trigger]charged(log,budget)
}
proof fn account<V,F,R:Gate<V,F>,P:PacketPort,I:Issuer>(
    r:&Reached<V,P>,k:nat,h:Horizon,raw:Tape,log:Seq<Call>,
)
    requires r.origin(R::config().e,R::config().c,k),setup::sourced::<I>(r.record().attempts@),
        R::handoff(r.row().start.0) ==> r.row().ready,
        forall|ch:Input|#[trigger]calls(log,ch)<=query_driver::cap(ch,R::config().e as nat,R::config().c as nat),
        ({
            let z=r.row();let cfg=R::config();let l=z.start.0;
            let coins=packet_reduction::tape(cfg.coins(l,h,raw));
            let extra=if R::handoff(l){pe::emitted(kept::answers(cfg.plan,cfg.publish,P::game(),(cfg.observer)(l),
                (cfg.initial)(l),z.start.1,z.start.2,Seq::empty(),coins))}else{Seq::empty()};
            log==z.prefix+extra
        }),
    ensures paid(R::config(),h,k,log),
{
    let cfg=R::config();let z=r.row();let t=r.record();let a=t.attempts@;
    let l=z.start.0;let s=z.start.1;let g=z.start.2;let go=R::handoff(l);
    let obs=(cfg.observer)(l);let m=(cfg.initial)(l);let coins=packet_reduction::tape(cfg.coins(l,h,raw));
    let rows=kept::answers(cfg.plan,cfg.publish,P::game(),obs,m,s,g,Seq::empty(),coins);
    let last=kept::trace(cfg.plan,cfg.publish,P::game(),obs,m,s,g,Seq::empty(),coins);
    let past=reached_driver::commands(setup::orders(a));
    let future=if go{last.commands}else{Seq::empty()};
    let extra=if go{pe::emitted(rows)}else{Seq::empty()};
    assert(go ==> a.len()>0 && k>0);
    assert(z.prefix =~= context::calls(setup::packets(a)));
    assert(z.prefix.len()==setup::charge(a));
    if go {
        kept::follows(cfg.plan,cfg.publish,P::game(),obs,m,s,g,Seq::empty(),coins,z.prefix);
        kept::projection(rows);
    } else {
        assert(unconditioned_packet::replay(s,z.prefix,future)==(s,z.prefix));
        assert(z.prefix+extra =~= z.prefix);
    }
    kept::append_replay(Snapshot::empty(cfg.e,cfg.c),Seq::empty(),past,future);
    assert(past.len()<=setup_commands(k));
    assert(future.len()<=suffix_limit(k,h.rounds) && extra.len()<=suffix_limit(k,h.rounds));
    assert(unconditioned_packet::replay(Snapshot::empty(cfg.e,cfg.c),Seq::empty(),past+future).1==log);
    assert(legal(log,cfg.e,cfg.c,k,h.rounds));
    assert forall|ch:Input| #[trigger]calls(log,ch)<=channel(ch,cfg.e as nat,cfg.c as nat,k,h.rounds) by{
        setup::channel_bound::<I>(a,ch);append_count(z.prefix,extra,ch);
        assert(calls(z.prefix,ch)<=setup_limit(ch,k));
    }
    assert forall|ch:Input| #[trigger]calls(log,ch)==calls(z.prefix,ch)+calls(extra,ch) by{append_count(z.prefix,extra,ch);}
    assert forall|ch:Input| #[trigger]calls(z.prefix,ch)<=setup_limit(ch,k) by{setup::channel_bound::<I>(a,ch);}
    assert(traffic(z.prefix)==0);
    partition(extra);scheduled_totals(log,cfg.e as nat,cfg.c as nat);
    assert(traffic(log)==traffic(extra));
    assert forall|budget:Assignment| envelope(cfg,h,k,budget) implies #[trigger]charged(log,budget) by{
        assert forall|i:int|0<=i<7 implies calls(log,packet_instance::port(i))<=#[trigger]budget.counts[i] by{
            assert(calls(log,packet_instance::port(i))<=channel(packet_instance::port(i),cfg.e as nat,cfg.c as nat,k,h.rounds));
        }
    }
}
pub fn finish<V,F,R:Gate<V,F>,P:PacketPort,I:Issuer>(
    r:Reached<V,P>,limit:usize,rounds:usize,width:usize,raw:&[bool],flip:bool,
)->(out:(bool,PublicQueue))
    requires r.live(R::config().e,R::config().c),r.origin(R::config().e,R::config().c,limit as nat),
        setup::sourced::<I>(r.record().attempts@),raw.len()==rounds as nat*width as nat,
        R::handoff(r.row().start.0) ==> r.row().ready && r.row().start.2.words.len()>=rounds,
    ensures ({
        let cfg=R::config();let h=Horizon{rounds:rounds as nat,bits_per_round:width as nat};let z=r.row();
        &&& out.0==(flip!=public_vote(cfg,P::game(),|s|R::handoff(s),|s|R::stopped(s),z.start,h,raw@))
        &&& paid(cfg,h,limit as nat,out.1.calls@) && query_driver::unique_lanes(out.1.calls@)
        &&& !R::handoff(z.start.0) ==> out.1.calls@==z.prefix
    }),
{
    let out=sequential_driver::finish::<V,F,R,P>(r,rounds,width,raw,flip);
    proof { account::<V,F,R,P,I>(&r,limit as nat,Horizon{rounds:rounds as nat,bits_per_round:width as nat},raw@,out.1.calls@); }
    out
}
pub fn execute<V,F,R:Gate<V,F>,P:PacketPort,D:Draw<V,F,P,R>>(
    x:&D::Entropy,limit:usize,rounds:usize,width:usize,raw:&[bool],flip:bool,
)->(out:(bool,PublicQueue))
    requires limit==D::limit(),raw.len()==rounds as nat*width as nat,
        R::handoff(D::project(*x).start.0) ==> D::project(*x).start.2.words.len()>=rounds,
    ensures ({
        let cfg=R::config();let h=Horizon{rounds:rounds as nat,bits_per_round:width as nat};let z=D::project(*x);
        &&& out.0==(flip!=public_vote(cfg,P::game(),|s|R::handoff(s),|s|R::stopped(s),z.start,h,raw@))
        &&& paid(cfg,h,limit as nat,out.1.calls@) && query_driver::unique_lanes(out.1.calls@)
        &&& !R::handoff(z.start.0) ==> out.1.calls@==z.prefix
    }),
{
    let r=D::draw(x);
    finish::<V,F,R,P,D::Authority>(r,limit,rounds,width,raw,flip)
}
}
}
