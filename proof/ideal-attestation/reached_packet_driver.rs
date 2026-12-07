// An actual qualified prefix owns the scheduler, public queue, challenger and remaining words.
pub mod reached_driver {
use super::*;
use public_context::{self as ctx,Challenges,Status,Journal,Issuer};
use packet_environment::{self as pe,PacketPort,PacketOracle};
use packet_reduction::{Reduction,Sealed,Seed};
use retained_packet_driver::{self as kept,Start};
use unconditioned_runtime::Gate;
use causal_coin_tree::Tape;
use query_driver::{Call,Driver,PublicQueue,Snapshot};
use trial_sampling::Horizon;

verus!{
pub struct Row<V,G>{
    pub start:Start<Seq<V>,G>, pub prefix:Seq<Call>, pub ready:bool,
}
pub open spec fn public_vote<V,F,M,U,A,B,G>(cfg:Reduction<Seq<V>,M,U,A,B,F>,g:PacketOracle<G,u64>,
    open:spec_fn(Seq<V>)->bool,stopped:spec_fn(Seq<V>)->bool,z:Start<Seq<V>,G>,h:Horizon,raw:Tape)->bool{
    if open(z.0){kept::vote(cfg,g,z,h,raw)}else{stopped(z.0)}
}
pub open spec fn decision<V,F,M,U,A,B,G>(cfg:Reduction<Seq<V>,M,U,A,B,F>,g:PacketOracle<G,u64>,
    open:spec_fn(Seq<V>)->bool,stopped:spec_fn(Seq<V>)->bool,row:Row<V,G>,h:Horizon,raw:Tape)->bool{
    if row.ready && open(row.start.0){kept::vote(cfg,g,row.start,h,raw)}else{stopped(row.start.0)}
}

// Only an actual public label is given to the suffix builder. A terminal result
// must yield a history on which the public handoff is closed.
pub trait Label<V,F,R:Gate<V,F>>{
    spec fn label(status:&Status,challenge:Seq<u8>,orders:ctx::Orders,rows:Seq<ctx::Published>)->Seq<V>;
    fn public(status:&Status,challenge:&[u8],history:&ctx::PublicHistory)->(out:Vec<V>)
        ensures out@==Self::label(status,challenge@,history.events@,history.rows()),R::handoff(out@) ==> status is Ready;
}

pub struct Origin<G>{pub seed:Seed<G>,pub orders:ctx::Orders,pub rows:Seq<ctx::Published>,pub status:Status}
pub open spec fn origin<V,G>(z:Row<V,G>,o:Origin<G>,e:usize,c:usize,port:PacketOracle<G,u64>)->bool{
    &&& ctx::schedule(Snapshot::empty(e,c),o.orders)==(z.start.1,true)
    &&& unconditioned_packet::replay(Snapshot::empty(e,c),Seq::empty(),commands(o.orders))==(z.start.1,z.prefix)
    &&& ctx::evolution(port,o.seed,o.rows)==(z.start.2,true)
    &&& z.prefix==ctx::calls(o.rows) && ctx::shape(o.rows) && z.prefix.len()==o.status.charges()
    &&& z.ready==(o.status is Ready) && z.start.2.words==o.seed.words.take((o.seed.words.len()-z.prefix.len()) as int)
}
pub struct Reached<V,P:PacketPort>{
    history:Vec<V>,ready:bool,d:Driver,q:PublicQueue,port:Sealed<P>,origin:Ghost<Origin<P::State>>,
}
impl<V,P:PacketPort> Reached<V,P>{
    pub closed spec fn row(&self)->Row<V,P::State>{
        Row{start:(self.history@,self.d.snapshot(),self.port.state()),prefix:self.q.calls@,ready:self.ready}
    }
    pub closed spec fn valid(&self,e:usize,c:usize)->bool{
        origin(self.row(),self.origin@,e,c,P::game()) && self.d.valid() && self.d.snapshot().accounts(self.q.calls@) && kept::calls(self.port.invocations())==self.q.calls@
        && self.d.snapshot().epochs_limit()==e && self.d.snapshot().attempts_limit()==c
    }
}
pub open spec fn commands(o:ctx::Orders)->Seq<query_driver::Command>{o.map(|_:int,p:(query_driver::Command,query_driver::Action)|p.0)}
pub proof fn scheduled(s:Snapshot,q:Seq<Call>,o:ctx::Orders)
    requires ctx::schedule(s,o).1,
    ensures unconditioned_packet::replay(s,q,commands(o))==(ctx::schedule(s,o).0,q+ctx::forwarded(o)),
    decreases o.len(),
{
    if o.len()==0{assert(commands(o).len()==0);assert(q+ctx::forwarded(o) =~= q);}
    else{
        let t=o.drop_last();let (cmd,a)=o.last();scheduled(s,q,t);
        let z=ctx::schedule(s,t).0;let k=q+ctx::forwarded(t);let last=seq![cmd];
        assert(commands(o) =~= commands(t)+last);kept::append_replay(s,q,commands(t),last);
        let (next,action)=z.eval(cmd);assert(action==a);
        let log=if let query_driver::Action::Forward(c)=a{k.push(c)}else{k};
        assert(last[0]==cmd && last.skip(1).len()==0);
        assert(unconditioned_packet::replay(z,k,last)==unconditioned_packet::replay(next,log,last.skip(1)));
        assert(unconditioned_packet::replay(next,log,last.skip(1))==(next,log));
        assert(ctx::schedule(s,o).0==next);
        if let query_driver::Action::Forward(c)=a {assert(q+ctx::forwarded(o) =~= k.push(c));}else{assert(q+ctx::forwarded(o)==k);}
    }
}
pub fn acquire<V,F,P:PacketPort,I:Issuer,R:Gate<V,F>,L:Label<V,F,R>>(
    e:usize,c:usize,issuer:&mut I,book:&mut Challenges,port:P,words:Vec<u64>,
    challenge:&[u8],deployment:[[u8;32];4],request:u32,response:u32,
)->(out:(Reached<V,P>,Status,Journal<P::State>))
    requires port.invocations().len()==0,words.len()>=3,
    ensures ({
        let (r,status,j)=out;let z=r.row();let g=Seed{inner:port.state(),words:words@};
        &&& r.valid(e,c) && z.ready==(status is Ready) && z.start.0==L::label(&status,challenge@,j.orders@,j.rows@)
        &&& R::handoff(z.start.0) ==> z.ready
        &&& ctx::schedule(Snapshot::empty(e,c),j.orders@)==(z.start.1,true)
        &&& unconditioned_packet::replay(Snapshot::empty(e,c),Seq::empty(),commands(j.orders@))==(z.start.1,z.prefix)
        &&& ctx::evolution(P::game(),g,j.rows@)==(z.start.2,true)
        &&& z.prefix==ctx::calls(j.rows@) && z.prefix.len()==status.charges() && ctx::shape(j.rows@)
        &&& z.start.2.words==words@.take((words.len()-status.charges()) as int)
        &&& match status.offered(){Some(o)=>ctx::sourced::<I>(o,j.rows@,challenge@,deployment,request,response),None=>true}
        &&& match status{Status::Ready(o)=>j.rows@[2].reply==Some(ctx::ready_bytes(&o)),_=>true}
    }),
{
    let ghost initial=Seed{inner:port.state(),words:words@};
    let(mut d,mut q)=pe::start(e,c);let mut p=Sealed::new(port,words);
    assert(ctx::named(p.invocations()) =~= q.calls@);
    let mut j=Journal::begin(&d,&q,&p);
    let status=ctx::bootstrap(issuer,book,&mut d,&mut q,&mut p,&mut j,challenge,deployment,request,response);
    proof{
        Snapshot::initial(e,c);ctx::handoff(&j,&d,&q,&p,&status);
        assert(kept::calls(p.invocations()) =~= ctx::named(p.invocations()));
        assert(q.calls@ =~= ctx::calls(j.rows@));
        scheduled(j.initial@,j.queue@,j.orders@);unconditioned_packet::replayed(j.initial@,j.queue@,commands(j.orders@));
    }
    let history=L::public(&status,challenge,&j.history);let ready=matches!(status,Status::Ready(_));
    let provenance=Ghost(Origin{seed:initial,orders:j.orders@,rows:j.rows@,status});
    let r=Reached{history,ready,d,q,port:p,origin:provenance};
    proof{
        let z=r.row();
        assert(origin(z,r.origin@,e,c,P::game()));
        assert(r.d.valid());
        assert(j.initial@.accounts(j.queue@));
        assert(r.d.snapshot().accounts(r.q.calls@));
        assert(kept::calls(r.port.invocations())==r.q.calls@);
        assert(r.d.snapshot().epochs_limit()==e && r.d.snapshot().attempts_limit()==c);
        assert(r.valid(e,c));
        assert(z.prefix.len()==status.charges());
        assert(z.start.2.words==words@.take((words.len()-status.charges()) as int));
        assert(z.start.0==L::label(&status,challenge@,j.orders@,j.rows@));
    }
    (r,status,j)
}

pub fn finish<V,F,R:Gate<V,F>,P:PacketPort>(mut r:Reached<V,P>,rounds:usize,width:usize,raw:&[bool],flip:bool)
    ->(out:(bool,PublicQueue))
    requires r.valid(R::config().e,R::config().c),raw.len()==rounds as nat*width as nat,
        r.row().ready && R::handoff(r.row().start.0) ==> r.row().start.2.words.len()>=rounds,
    ensures ({
        let z=r.row();let cfg=R::config();let h=Horizon{rounds:rounds as nat,bits_per_round:width as nat};
        let go=z.ready && R::handoff(z.start.0);
        let obs=(cfg.observer)(z.start.0);let m=(cfg.initial)(z.start.0);
        let coins=packet_reduction::tape(cfg.coins(z.start.0,h,raw@));
        let extra=if go{pe::emitted(kept::answers(cfg.plan,cfg.publish,P::game(),obs,m,z.start.1,z.start.2,Seq::empty(),coins))}else{Seq::empty()};
        &&& out.0==(flip!=decision(cfg,P::game(),|s|R::handoff(s),|s|R::stopped(s),z,h,raw@))
        &&& out.1.calls@==z.prefix+extra && query_driver::unique_lanes(out.1.calls@)
        &&& forall|ch:query_driver::Input| #[trigger]query_driver::calls(out.1.calls@,ch)<=query_driver::cap(ch,cfg.e as nat,cfg.c as nat)
    }),
{
    let local=r.history.as_slice();proof{R::public_input(local);}
    let result=if r.ready && R::open(local){
        kept::resume::<Seq<V>,F,R,P>(local,&mut r.d,&mut r.q,&mut r.port,rounds,width,raw,flip)
    }else{
        proof{r.d.snapshot().limits(r.q.calls@,r.q.calls@.len());assert(r.q.calls@+Seq::<Call>::empty() =~= r.q.calls@);}
        flip!=R::final_prefix(local)
    };
    (result,r.q)
}

pub open spec fn covers(e:usize,c:usize,budget:packet_math::Assignment)->bool{
    budget.counts.len()==10 && forall|j:int|0<=j<7 ==> query_driver::cap(packet_instance::port(j),e as nat,c as nat)<=#[trigger]budget.counts[j]
}
pub open spec fn charged(log:Seq<Call>,budget:packet_math::Assignment)->bool{
    forall|j:int|0<=j<7 ==> query_driver::calls(log,packet_instance::port(j))<=#[trigger]budget.counts[j]
}
pub proof fn charge(log:Seq<Call>,e:usize,c:usize)
    requires forall|ch:query_driver::Input|#[trigger]query_driver::calls(log,ch)<=query_driver::cap(ch,e as nat,c as nat),
    ensures forall|budget:packet_math::Assignment| covers(e,c,budget) ==> #[trigger]charged(log,budget),
{
    assert forall|budget:packet_math::Assignment| covers(e,c,budget) implies #[trigger]charged(log,budget) by {
        assert forall|j:int|0<=j<7 implies query_driver::calls(log,packet_instance::port(j))<=#[trigger]budget.counts[j] by {
            assert(query_driver::calls(log,packet_instance::port(j))<=query_driver::cap(packet_instance::port(j),e as nat,c as nat));
        }
    }
}
pub trait Draw<V,F,P:PacketPort,R:Gate<V,F>>{
    type Entropy;
    spec fn project(x:Self::Entropy)->Row<V,P::State>;
    fn draw(x:&Self::Entropy)->(r:Reached<V,P>)
        ensures r.valid(R::config().e,R::config().c),r.row()==Self::project(*x),R::handoff(r.row().start.0) ==> r.row().ready;
}
pub fn execute<V,F,R:Gate<V,F>,P:PacketPort,D:Draw<V,F,P,R>>(x:&D::Entropy,rounds:usize,width:usize,raw:&[bool],flip:bool)
    ->(out:(bool,PublicQueue))
    requires raw.len()==rounds as nat*width as nat,
        R::handoff(D::project(*x).start.0) ==> D::project(*x).start.2.words.len()>=rounds,
    ensures ({
        let z=D::project(*x);let cfg=R::config();let h=Horizon{rounds:rounds as nat,bits_per_round:width as nat};
        &&& out.0==(flip!=public_vote(cfg,P::game(),|s|R::handoff(s),|s|R::stopped(s),z.start,h,raw@))
        &&& forall|budget:packet_math::Assignment|covers(cfg.e,cfg.c,budget) ==> #[trigger]charged(out.1.calls@,budget)
        &&& !R::handoff(z.start.0) ==> out.1.calls@==z.prefix
        &&& query_driver::unique_lanes(out.1.calls@)
        &&& forall|ch:query_driver::Input| #[trigger]query_driver::calls(out.1.calls@,ch)<=query_driver::cap(ch,cfg.e as nat,cfg.c as nat)
    }),
{
    let r=D::draw(x);
    proof{assert(r.row().prefix+Seq::<Call>::empty() =~= r.row().prefix);}
    let out=finish::<V,F,R,P>(r,rounds,width,raw,flip);
    proof{charge(out.1.calls@,R::config().e,R::config().c);}
    out
}
}
}
