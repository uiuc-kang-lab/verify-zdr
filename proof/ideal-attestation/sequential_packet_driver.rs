// One public setup policy followed by its continuation on the same packet challenger.
pub mod sequential_driver {
use super::*;
use multi_context::{self as setup, Policy, Transcript};
use public_context::{self as ctx, Challenges, Issuer};
use packet_environment::{self as pe, PacketPort};
use packet_reduction::{Sealed, Seed};
use query_driver::{Call, Driver, PublicQueue, Snapshot};
use reached_driver::{Row, charge, charged, covers, public_vote};
use retained_packet_driver as kept;
use trial_sampling::Horizon;
use unconditioned_runtime::Gate;

verus! {
pub struct PublicHistory {
    pub end:setup::End,
    pub attempts:Seq<setup::PublicAttempt>,
}
pub open spec fn visible(t:&Transcript)->PublicHistory {
    PublicHistory{end:t.end,attempts:setup::public(t.attempts@)}
}
pub trait Label<V,F,R:Gate<V,F>> {
    spec fn label(t:PublicHistory)->Seq<V>;
    fn public(t:&Transcript)->(history:Vec<V>)
        ensures history@==Self::label(visible(t)), R::handoff(history@) ==> setup::open(t.attempts@);
}

pub struct Reached<V,P:PacketPort> {
    history:Vec<V>,
    driver:Driver,
    queue:PublicQueue,
    port:Sealed<P>,
    transcript:Ghost<Transcript>,
    initial:Ghost<Seed<P::State>>,
}

impl<V,P:PacketPort> Reached<V,P> {
    pub closed spec fn row(&self)->Row<V,P::State> {
        Row{start:(self.history@,self.driver.snapshot(),self.port.state()),prefix:self.queue.calls@,
            ready:setup::open(self.transcript@.attempts@)}
    }
    pub closed spec fn record(&self)->Transcript { self.transcript@ }
    pub closed spec fn seed(&self)->Seed<P::State> { self.initial@ }
    pub closed spec fn wires(&self)->Seq<pe::Wire> { self.port.invocations() }
    pub open spec fn origin(&self,e:usize,c:usize,limit:nat)->bool {
        let z=self.row();
        let t=self.record();
        &&& setup::post::<P>(&t,limit,Snapshot::empty(e,c),Seq::empty(),Seq::empty(),self.seed(),
                z.start.1,z.prefix,self.wires(),z.start.2)
        &&& unconditioned_packet::replay(Snapshot::empty(e,c),Seq::empty(),
                reached_driver::commands(setup::orders(t.attempts@)))==(z.start.1,z.prefix)
        &&& z.start.2.words==self.seed().words.take((self.seed().words.len()-z.prefix.len()) as int)
        &&& z.ready==setup::open(t.attempts@)
    }
    pub closed spec fn live(&self,e:usize,c:usize)->bool {
        &&& self.driver.valid()
        &&& self.driver.snapshot().accounts(self.queue.calls@)
        &&& kept::calls(self.port.invocations())==self.queue.calls@
        &&& self.driver.snapshot().epochs_limit()==e && self.driver.snapshot().attempts_limit()==c
    }
    pub open spec fn follows<F,R:Gate<V,F>,K:Policy,L:Label<V,F,R>>(
        &self,policy:&K,limit:usize,e:usize,c:usize)->bool
    {
        let t=self.record();
        &&& self.live(e,c) && self.origin(e,c,limit as nat)
        &&& setup::policy_path(policy,&t,limit as nat)
        &&& self.row().start.0==L::label(visible(&t))
        &&& R::handoff(self.row().start.0) ==> self.row().ready
    }
}

pub fn acquire<V,F,R:Gate<V,F>,P:PacketPort,I:Issuer,K:Policy,L:Label<V,F,R>>(
    e:usize,c:usize,policy:&K,limit:usize,issuer:&mut I,book:&mut Challenges,port:P,words:Vec<u64>,
)->(out:(Reached<V,P>,Transcript))
    requires port.invocations().len()==0,words.len()>=setup::reserve(limit as nat),
    ensures ({
        let (r,t)=out;
        &&& r.follows::<F,R,K,L>(policy,limit,e,c) && r.record()==t
        &&& r.seed()==(Seed{inner:port.state(),words:words@})
        &&& setup::sourced::<I>(t.attempts@)
    }),
{
    let ghost initial=Seed{inner:port.state(),words:words@};
    let(mut driver,mut queue)=pe::start(e,c);
    let mut sealed=Sealed::new(port,words);
    assert(port.invocations() =~= Seq::empty());
    assert(queue.calls@ =~= Seq::empty());
    assert(ctx::named(sealed.invocations()) =~= queue.calls@);
    let transcript=setup::run(policy,issuer,book,&mut driver,&mut queue,&mut sealed,limit);
    let history=L::public(&transcript);
    proof {
        let orders=setup::orders(transcript.attempts@);
        Snapshot::initial(e,c);
        reached_driver::scheduled(Snapshot::empty(e,c),Seq::empty(),orders);
        unconditioned_packet::replayed(Snapshot::empty(e,c),Seq::empty(),reached_driver::commands(orders));
        assert(queue.calls@ =~= ctx::calls(setup::packets(transcript.attempts@)));
        assert(kept::calls(sealed.invocations()) =~= ctx::named(sealed.invocations()));
    }
    let reached=Reached{history,driver,queue,port:sealed,transcript:Ghost(transcript),initial:Ghost(initial)};
    proof {
        assert(reached.origin(e,c,limit as nat));
        assert(reached.live(e,c));
    }
    (reached,transcript)
}

pub fn finish<V,F,R:Gate<V,F>,P:PacketPort>(mut r:Reached<V,P>,rounds:usize,width:usize,raw:&[bool],flip:bool)
    ->(out:(bool,PublicQueue))
    requires r.live(R::config().e,R::config().c),
        R::handoff(r.row().start.0) ==> r.row().ready && r.row().start.2.words.len()>=rounds,
        raw.len()==rounds as nat*width as nat,
    ensures ({
        let z=r.row(); let cfg=R::config(); let h=Horizon{rounds:rounds as nat,bits_per_round:width as nat};
        let go=R::handoff(z.start.0);
        let obs=(cfg.observer)(z.start.0); let m=(cfg.initial)(z.start.0);
        let coins=packet_reduction::tape(cfg.coins(z.start.0,h,raw@));
        let extra=if go{pe::emitted(kept::answers(cfg.plan,cfg.publish,P::game(),obs,m,z.start.1,z.start.2,Seq::empty(),coins))}else{Seq::empty()};
        &&& out.0==(flip!=public_vote(cfg,P::game(),|s|R::handoff(s),|s|R::stopped(s),z.start,h,raw@))
        &&& out.1.calls@==z.prefix+extra && query_driver::unique_lanes(out.1.calls@)
        &&& !go ==> out.1.calls@==z.prefix
        &&& forall|ch:query_driver::Input| #[trigger]query_driver::calls(out.1.calls@,ch)<=query_driver::cap(ch,cfg.e as nat,cfg.c as nat)
        &&& forall|budget:packet_math::Assignment|covers(cfg.e,cfg.c,budget) ==> #[trigger]charged(out.1.calls@,budget)
    }),
{
    let history=r.history.as_slice();
    proof { R::public_input(history); }
    let vote=if R::open(history) {
        kept::resume::<Seq<V>,F,R,P>(history,&mut r.driver,&mut r.queue,&mut r.port,rounds,width,raw,flip)
    }else{
        proof {
            r.driver.snapshot().limits(r.queue.calls@,r.queue.calls@.len());
            assert(r.queue.calls@+Seq::<Call>::empty() =~= r.queue.calls@);
        }
        flip!=R::final_prefix(history)
    };
    proof { charge(r.queue.calls@,R::config().e,R::config().c); }
    (vote,r.queue)
}

pub trait Draw<V,F,P:PacketPort,R:Gate<V,F>> {
    type Entropy;
    type Authority:Issuer;
    type Script:Policy;
    type Format:Label<V,F,R>;
    spec fn policy()->Self::Script;
    spec fn limit()->usize;
    spec fn project(x:Self::Entropy)->Row<V,P::State>;
    fn draw(x:&Self::Entropy)->(r:Reached<V,P>)
        ensures r.row()==Self::project(*x), setup::sourced::<Self::Authority>(r.record().attempts@),
            r.follows::<F,R,Self::Script,Self::Format>(&Self::policy(),Self::limit(),R::config().e,R::config().c);
}

// Instantiate the two reached-draw contracts under one public setup program.
// The challenger states and entropy samples remain arm-specific.
pub fn shared_setup<V,F,R:Gate<V,F>,P:PacketPort,Q:PacketPort,
    D:Draw<V,F,P,R>,E:Draw<V,F,Q,R,Script=D::Script,Format=D::Format>>(
    left:&D::Entropy,right:&E::Entropy,
)->(pair:(Reached<V,P>,Reached<V,Q>))
    requires D::policy()==E::policy(),D::limit()==E::limit(),
    ensures ({
        let (a,b)=pair;let cfg=R::config();
        &&& a.follows::<F,R,D::Script,D::Format>(&D::policy(),D::limit(),cfg.e,cfg.c)
        &&& b.follows::<F,R,D::Script,D::Format>(&D::policy(),D::limit(),cfg.e,cfg.c)
        &&& a.row()==D::project(*left) && b.row()==E::project(*right)
        &&& setup::sourced::<D::Authority>(a.record().attempts@)
        &&& setup::sourced::<E::Authority>(b.record().attempts@)
    }),
{
    (D::draw(left),E::draw(right))
}

pub fn execute<V,F,R:Gate<V,F>,P:PacketPort,D:Draw<V,F,P,R>>(x:&D::Entropy,rounds:usize,width:usize,raw:&[bool],flip:bool)
    ->(out:(bool,PublicQueue))
    requires raw.len()==rounds as nat*width as nat,
        R::handoff(D::project(*x).start.0) ==> D::project(*x).start.2.words.len()>=rounds,
    ensures ({
        let z=D::project(*x); let cfg=R::config(); let h=Horizon{rounds:rounds as nat,bits_per_round:width as nat};
        &&& out.0==(flip!=public_vote(cfg,P::game(),|s|R::handoff(s),|s|R::stopped(s),z.start,h,raw@))
        &&& !R::handoff(z.start.0) ==> out.1.calls@==z.prefix
        &&& query_driver::unique_lanes(out.1.calls@)
        &&& forall|budget:packet_math::Assignment|covers(cfg.e,cfg.c,budget) ==> #[trigger]charged(out.1.calls@,budget)
    }),
{
    let reached=D::draw(x);
    finish::<V,F,R,P>(reached,rounds,width,raw,flip)
}
}
}
