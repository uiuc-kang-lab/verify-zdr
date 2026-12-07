// Project full attempt events to the original u16 format and continue the same retained setup.
pub mod attempt_observer_bridge {
use super::*;
use attempt_event_format as ev;
use causal_coin_tree::Tape;
use device_prefix::{Own,endpoints::{End,Prefix}};
use header_round::Visible;
use measured_application::{Viewer,experiment,accept};
use multi_context as mc;
use packet_environment::{PacketOracle,PacketPort};
use packet_reduction::{Builder,Reduction,Seed,tape,world};
use public_observer_projection as projection;
use public_observer_capture as capture;
use query_driver::{PublicQueue,Snapshot};
use recorded_setup_export as rec;
use retained_fixture::Agent;
use reached_driver::public_vote;
use retained_packet_driver as kept;
use sequential_driver as seq;
use sequential_fixture::Public;
use trial_sampling::{Horizon,Sampling};
use unconditioned_runtime::Gate;
verus! {
pub type Config<V>=Reduction<Seq<V>,(nat,bool),(),(),(nat,bool),u8>;
pub type Retained<G>=(Snapshot,Seed<G>);
pub type State<G>=(((nat,bool),Snapshot),Seed<G>);
pub open spec fn old(h:seq::PublicHistory)->Seq<u16> {<Public as seq::Label<u16,u8,Agent>>::label(h)}
pub open spec fn summary<const H:usize>(h:Seq<ev::Event<H>>)->Seq<u16> {
    capture::terminal(h,|e:ev::Event<H>|ev::decode(e),|h:Seq<ev::Event<H>>|ev::reason(h),|p:seq::PublicHistory|old(p))
}
pub open spec fn rich_cfg<const H:usize>()->Config<ev::Event<H>> {<Agent as Builder<Seq<ev::Event<H>>,u8>>::config()}
pub open spec fn coarse_cfg()->Config<u16> {<Agent as Builder<Seq<u16>,u8>>::config()}

// The Gate and the historical Format use the same open and stopped classes, including an empty limit.
pub proof fn classes<const H:usize>(h:Seq<ev::Event<H>>)
    ensures summary(h)==seq![if ev::stopped(h){2u16}else if ev::go(h){1u16}else{0u16}],
        ev::go(h)==<Agent as Gate<u16,u8>>::handoff(summary(h)),ev::stopped(h)==<Agent as Gate<u16,u8>>::stopped(summary(h)),
{
    let attempts=h.map(|_:int,e:ev::Event<H>|ev::decode(e));
    if h.len()>0 {assert(attempts.last()==ev::decode(h.last()));
        if !ev::stopped(h){assert(h.last().result==18);assert(attempts.last().result==mc::ResultCode::Ready);}}
}
pub proof fn source<const H:usize,P:PacketPort,K:mc::Policy>(r:&seq::Reached<ev::Event<H>,P>,d:&rec::Document,k:&K,e:usize,c:usize)
    requires r.follows::<u8,Agent,K,ev::Format>(k,H,e,c),
        d.encodes::<ev::Event<H>,ev::Codec>(seq::visible(&r.record()),r.row().start.0,ev::go(r.row().start.0)),
    ensures ({let h=r.row().start.0;
        &&& summary(h)==old(seq::visible(&r.record())) && summary(h)==old(d.visible())
        &&& h==ev::events::<H>(d.visible()) && ev::reason(h)==d.visible().end
        &&& d.handoff==<Agent as Gate<u16,u8>>::handoff(summary(h))
        &&& ev::stopped(h)==<Agent as Gate<u16,u8>>::stopped(summary(h))}),
{
    ev::document::<H,P,K>(r,d,k,e,c);
    let h=r.row().start.0;
    let dec=|a:ev::Event<H>|ev::decode(a);
    assert(h==d.label::<ev::Event<H>,ev::Codec>());
    assert(h.map(|_:int,a:ev::Event<H>|ev::decode(a))==d.visible().attempts);
    assert(h.map(|_:int,a:ev::Event<H>|dec(a)) =~= h.map(|_:int,a:ev::Event<H>|ev::decode(a)));
    capture::typed(d.visible(),h,dec,|x:Seq<ev::Event<H>>|ev::reason(x),|t:seq::PublicHistory|old(t));
    classes(h);
}
pub proof fn continuation<const H:usize,G>(h:Seq<ev::Event<H>>,snap:Snapshot,seed:Seed<G>,game:PacketOracle<G,u64>,hz:Horizon,bits:Tape)
    ensures ({let a=rich_cfg::<H>();let b=coarse_cfg();let u=summary(h);
        let x=(h,snap,seed);let y=(u,snap,seed);let v=(a.observer)(h);let m=(a.initial)(h);
        let t=tape(a.coins(h,hz,bits));
        &&& v==(b.observer)(u) && m==(b.initial)(u) && a.coins(h,hz,bits)==b.coins(u,hz,bits)
        &&& a.plan==b.plan && a.publish==b.publish
        &&& (kept::sampler(a).initial)(x)==(kept::sampler(b).initial)(y)
        &&& run(world(a.plan,a.publish,game),v.env,v.host,((m,snap),seed),Seq::empty(),t)
            ==run(world(b.plan,b.publish,game),(b.observer)(u).env,(b.observer)(u).host,
                (((b.initial)(u),snap),seed),Seq::empty(),tape(b.coins(u,hz,bits)))
        &&& public_vote(a,game,|xs:Seq<ev::Event<H>>|ev::go(xs),|xs:Seq<ev::Event<H>>|ev::stopped(xs),x,hz,bits)
            ==public_vote(b,game,|xs:Seq<u16>|<Agent as Gate<u16,u8>>::handoff(xs),|xs:Seq<u16>|<Agent as Gate<u16,u8>>::stopped(xs),y,hz,bits)}),
{
    classes(h);
    assert(rich_cfg::<H>().coins(h,hz,bits) =~= coarse_cfg().coins(summary(h),hz,bits));
}
pub fn read_summary(d:&rec::Document)->(value:u16)
    ensures seq![value]==old(d.visible()),
{
    let n=d.attempts.len();
    if n>0 {assert(d.visible().attempts.last()==d.attempts@[n as int-1].read());}
    if d.end>=2{2u16}else if d.end==0 && n>0 && d.attempts[n-1].result>=18{1u16}else{0u16}
}
// The live object is consumed once. The return includes its historical-format value and the
// existing suffix vote/queue. No second issuer, policy execution or new port is constructed.
pub fn finish<const H:usize,P:PacketPort,K:mc::Policy>(r:seq::Reached<ev::Event<H>,P>,d:&rec::Document,
    policy:&K,rounds:usize,width:usize,bits:&[bool],flip:bool)->(o:(u16,bool,PublicQueue))
    requires r.follows::<u8,Agent,K,ev::Format>(policy,H,3,1),
        d.encodes::<ev::Event<H>,ev::Codec>(seq::visible(&r.record()),r.row().start.0,ev::go(r.row().start.0)),
        d.handoff ==> r.row().start.2.words.len()>=rounds,bits.len()==rounds as nat*width as nat,
    ensures ({let z=r.row();let s=summary(z.start.0);let cfg=coarse_cfg();let h=Horizon{rounds:rounds as nat,bits_per_round:width as nat};
        let obs=(cfg.observer)(s);let m=(cfg.initial)(s);let coins=tape(cfg.coins(s,h,bits@));
        let extra=if <Agent as Gate<u16,u8>>::handoff(s){packet_environment::emitted(kept::answers(cfg.plan,cfg.publish,P::game(),
            obs,m,z.start.1,z.start.2,Seq::empty(),coins))}else{Seq::empty()};
        &&& seq![o.0]==s && s==old(d.visible())
        &&& o.1==(flip!=public_vote(cfg,P::game(),|v:Seq<u16>|<Agent as Gate<u16,u8>>::handoff(v),
            |v:Seq<u16>|<Agent as Gate<u16,u8>>::stopped(v),(s,z.start.1,z.start.2),h,bits@))
        &&& o.2.calls@==z.prefix+extra && query_driver::unique_lanes(o.2.calls@)}),
{
    let value=read_summary(d);let ghost state=r.row().start;
    proof {
        source::<H,P,K>(&r,d,policy,3,1);
        continuation(state.0,state.1,state.2,P::game(),Horizon{rounds:rounds as nat,bits_per_round:width as nat},bits@);
    }
    let (guess,queue)=seq::finish::<ev::Event<H>,u8,Agent,P>(r,rounds,width,bits,flip);
    (value,guess,queue)
}
// These are the original retained sampler states and draws at a measured endpoint.
pub open spec fn sampled<V,G>(cfg:Config<V>)->Sampling<End<Retained<G>,V>,State<G>,(u64,u64)>{
    let s=kept::sampler(cfg);
    Sampling{initial:|e:End<Retained<G>,V>|(s.initial)((e.1,e.0.0,e.0.1)),
        draw:|e:End<Retained<G>,V>,i:int,b:Tape|(s.draw)((e.1,e.0.0,e.0.1),i,b)}
}
pub proof fn side_sampler<V,G>(side:reached_application::Side<Retained<G>,V,(nat,bool),(),(),(nat,bool),u8,G>)
    requires side.extract==(|e:End<Retained<G>,V>|e.0),
    ensures side.sampler()==sampled(side.cfg),
{
    let a=side.sampler();let b=sampled(side.cfg);assert(a.initial =~= b.initial);assert(a.draw =~= b.draw);
}
pub proof fn measured<const H:usize,G,I,J>(a:Prefix<Retained<G>,ev::Event<H>,I>,oa:Own<Retained<G>,I,ev::Event<H>>,
    b:Prefix<Retained<G>,u16,J>,ob:Own<Retained<G>,J,u16>,game:PacketOracle<G,u64>,v:Viewer<u16,Visible<u8>,(),()>,hz:Horizon)
    requires a.handoff==(|h:Seq<ev::Event<H>>|ev::go(h)),b.handoff==(|h:Seq<u16>|<Agent as Gate<u16,u8>>::handoff(h)),
        projection::image(a.actual(oa),b.actual(ob),|e:End<Retained<G>,ev::Event<H>>|(e.0,summary(e.1))),
    ensures ({let q=|x:Seq<ev::Event<H>>|summary(x);let lift=projection::pull(q,v);let ac=rich_cfg::<H>();let bc=coarse_cfg();
        let rich=experiment(a,oa,world(ac.plan,ac.publish,game),sampled(ac),lift,hz);
        let coarse=experiment(b,ob,world(bc.plan,bc.publish,game),sampled(bc),v,hz);
        &&& projection::image(rich,coarse,|t:measured_application::Transcript<ev::Event<H>,Visible<u8>>|projection::show(q,t))
        &&& weight(rich)==weight(coarse) && accept(lift,rich)==accept(v,coarse)}),
{
    let ac=rich_cfg::<H>();let bc=coarse_cfg();let aa=projection::Column{prefix:a,own:oa,sampler:sampled(ac)};
    let bb=projection::Column{prefix:b,own:ob,sampler:sampled(bc)};
    let q=|x:Seq<ev::Event<H>>|summary(x);let keep=|e:End<Retained<G>,ev::Event<H>>|e.0;
    let xs=a.actual(oa);
    assert forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 implies projection::resumes(aa,bb,q,keep,hz,xs[i].0) by {classes(xs[i].0.1);}
    assert((|e:End<Retained<G>,ev::Event<H>>|projection::endpoint(q,keep,e)) =~= (|e:End<Retained<G>,ev::Event<H>>|(e.0,summary(e.1))));
    projection::arm(aa,bb,world(ac.plan,ac.publish,game),q,keep,v,hz);
}
}
}
