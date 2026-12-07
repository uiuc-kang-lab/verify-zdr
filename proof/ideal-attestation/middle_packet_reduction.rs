pub mod packet_reduction {
use super::*;
use causal_coin_tree::{Tape,fair,fair_support};
use header_round::Visible;
use trial_sampling::{Horizon,Sampling,Strategies,Observer,tickets,trials,sample};
use packet_environment as pe;
use query_driver::{Action,Address,Call,Command,Driver,PublicQueue,Snapshot,Input};
use pe::arguments::{Arguments,Buffers};
use pe::{PacketOracle,PacketPort,Wire};
use confined_boundary::receipt_channel_hybrid::guess;
verus! {

// Only the challenger sees this state. The next word is the last word on the
// private stack. Silent submitted calls advance it; local steps never do.
pub struct Seed<G>{pub inner:G,pub words:Seq<u64>}
pub open spec fn stream<G>(port:PacketOracle<G,u64>)->PacketOracle<Seed<G>,u64>{
    |s:Seed<G>,wire:Wire,_:u64|{
        let n=s.words.len();let k=if n>0{s.words.last()}else{0};
        let (inner,reply)=port(s.inner,wire,k);
        (Seed{inner,words:if n>0{s.words.drop_last()}else{s.words}},reply)
    }
}
pub struct Sealed<P:PacketPort>{inner:P,words:Vec<u64>}
impl<P:PacketPort> Sealed<P>{
    pub fn new(inner:P,words:Vec<u64>)->(s:Self)
        ensures s.state()==(Seed{inner:inner.state(),words:words@}),s.invocations()==inner.invocations(),
    {Self{inner,words}}
    pub fn into_parts(self)->(out:(P,Vec<u64>))
        ensures out.0.state()==self.state().inner,out.1@==self.state().words,out.0.invocations()==self.invocations(),
    {(self.inner,self.words)}
}
impl<P:PacketPort> PacketPort for Sealed<P>{
    type State=Seed<P::State>;
    closed spec fn state(&self)->Self::State{Seed{inner:self.inner.state(),words:self.words@}}
    closed spec fn invocations(&self)->Seq<Wire>{self.inner.invocations()}
    open spec fn game()->PacketOracle<Self::State,u64>{stream(P::game())}
    fn invoke(&mut self,call:Call,address:Address,args:Arguments,_coin:u64)->(out:Option<Vec<u8>>){
        let ghost prior=self.words@;
        let word=match self.words.pop(){Some(v)=>v,None=>0};
        proof {if prior.len()>0{assert(self.words@ =~= prior.drop_last());}else{assert(self.words@ =~= prior);}}
        self.inner.invoke(call,address,args,word)
    }
}

// Executable local algorithms communicate with the challenger only by the
// selected packet and reply. Plan, observer and output test are fixed at setup.
pub trait Machine {
    type M; type B; type U; type A; type P; type Token;
    spec fn local(&self)->Self::M;
    spec fn past(&self)->History<Self::P>;
    spec fn observer(&self)->Strategies<Self::P,Self::U,Self::A>;
    spec fn plan()->pe::Plan<Self::M,Self::U,Self::A,u64,Self::B>;
    spec fn publish()->pe::Publish<Self::B,Self::M,Self::P>;
    spec fn saved(t:&Self::Token)->Self::B;
    fn command(&self,coin:u64)->(out:Option<(Self::Token,Command,Buffers)>)
        ensures ({
            let s=self.observer();let h=self.past();let cmd=(s.env)(h);
            &&& out.is_some()==cmd.is_some()
            &&& out matches Some((t,order,buf)) ==> {
                let (u,signal)=cmd.unwrap();
                Self::plan()(self.local(),u,(s.host)(host_history(h),signal),coin)==(Self::saved(&t),order,buf.data())
            }
        });
    fn receive(&mut self,t:Self::Token,action:Action,reply:Option<Vec<u8>>,local_coin:u64)
        requires (old(self).observer().env)(old(self).past()).is_some(),
            ({let h=old(self).past();let obs=old(self).observer();let cmd=(obs.env)(h).unwrap();
              Self::saved(&t)==Self::plan()(old(self).local(),cmd.0,(obs.host)(host_history(h),cmd.1),local_coin).0}),
        ensures ({
            let s=old(self).observer();let h=old(self).past();let cmd=(s.env)(h).unwrap();
            let (m,p,r)=Self::publish()(Self::saved(&t),action,pe::bytes(reply));
            &&& final(self).observer()==s && final(self).local()==m
            &&& final(self).past()==h.push(Round{signal:cmd.1,public:p,private:r})
        });
    fn decide(&self)->(out:bool) ensures out==(self.observer().test)(self.past());
}
pub open spec fn tape(coins:Seq<u64>)->Seq<(u64,u64)>{coins.map(|_:int,c:u64|(c,0u64))}
pub open spec fn world<M,U,A,B,P,G>(plan:pe::Plan<M,U,A,u64,B>,publish:pe::Publish<B,M,P>,base:PacketOracle<G,u64>)
    ->World<((M,Snapshot),Seed<G>),(u64,u64),P,U,A>{
    shared_bit::driver(pe::prepare(plan),pe::finish(publish),pe::lift(stream(base)))
}
// This loop also checks the actual word clock against the number of emitted
// calls. The reserve premise rules out exhaustion on a forwarded silent call.
pub fn drive<R:Machine,P:PacketPort>(r:&mut R,d:&mut Driver,q:&mut PublicQueue,port:&mut Sealed<P>,
    coins:&[u64],complement:bool)->(out:bool)
    requires old(d).valid(),old(port).state().words.len()>=coins.len(),
    ensures ({
        let obs=old(r).observer();let m=old(r).local();let s=old(d).snapshot();let g=old(port).state();let h=old(r).past();
        let replies=shared_bit::queries(pe::prepare(R::plan()),pe::finish(R::publish()),pe::lift(stream(P::game())),
            obs.env,obs.host,(m,s),g,h,tape(coins@));
        let log=pe::emitted(replies);
        let final_h=run(world(R::plan(),R::publish(),P::game()),obs.env,obs.host,((m,s),g),h,tape(coins@));
        &&& final(r).past()==final_h && final(r).observer()==obs && out==(complement!=(obs.test)(final_h))
        &&& final(q).calls@==old(q).calls@+log && final(port).invocations().len()==old(port).invocations().len()+log.len()
        &&& final(port).state().words==g.words.take((g.words.len()-log.len()) as int)
        &&& log.len()<=coins.len() && final(d).valid()
    }),
    decreases coins.len(),
{
    let ghost h=r.past();let ghost obs=r.observer();let ghost so=d.snapshot();let ghost seed=port.state();let ghost m=r.local();
    let ghost oldq=q.calls@;let ghost n=port.invocations().len();
    if coins.len()>0 {
        if let Some((t,order,data))=r.command(coins[0]) {
            let ghost cmd=(obs.env)(h).unwrap();let ghost a=(obs.host)(host_history(h),cmd.1);
            let ghost st=R::plan()(m,cmd.0,a,coins@[0]);let ghost act=so.eval(order).1;
            let ghost packet=pe::wire(act,data.data());
            let (action,reply)=pe::dispatch(d,q,port,order,data,0);
            let ghost first=(packet,pe::bytes(reply));
            r.receive(t,action,reply,coins[0]);
            let tail=&coins[1..];
            assert(tape(coins@).skip(1) =~= tape(tail@));
            assert(port.state().words.len()>=tail.len());
            let ghost next=port.state();let ghost newq=q.calls@;let ghost after_n=port.invocations().len();
            let ghost rest=shared_bit::queries(pe::prepare(R::plan()),pe::finish(R::publish()),pe::lift(stream(P::game())),
                obs.env,obs.host,(r.local(),d.snapshot()),next,r.past(),tape(tail@));
            let ghost all=shared_bit::queries(pe::prepare(R::plan()),pe::finish(R::publish()),pe::lift(stream(P::game())),
                obs.env,obs.host,(m,so),seed,h,tape(coins@));
            assert(all==seq![first]+rest);assert(all.skip(1) =~= rest);
            match action {
                Action::Forward(c)=>{
                    assert(pe::emitted(all) =~= seq![c]+pe::emitted(rest));
                    assert(oldq+pe::emitted(all) =~= newq+pe::emitted(rest));
                    assert(next.words =~= seed.words.drop_last());
                },
                _=>{assert(pe::emitted(all)==pe::emitted(rest));}
            }
            let out=drive(r,d,q,port,tail,complement);
            proof {
                let cut=seed.words.len()-pe::emitted(all).len();
                assert(pe::emitted(rest).len()<=tail.len());
                assert(next.words.len()-pe::emitted(rest).len()==cut);
                assert(port.state().words==next.words.take(cut));
                assert(next.words.take(cut) =~= seed.words.take(cut));
            }
            return out;
        }
    }
    assert(oldq+Seq::<Call>::empty() =~= oldq);
    assert(seed.words.take(seed.words.len() as int) =~= seed.words);
    complement!=r.decide()
}

// Fixed initial state, adaptive commands, silent returns, stop and final test
// all use the same entry point as the sampled observer.
pub fn sampled_run<L,V,R:Machine<P=Visible<V>>,P:PacketPort>(r:&mut R,inner:P,words:Vec<u64>,
    e:usize,c:usize,coins:&[u64],flip:bool,
    Ghost(cfg):Ghost<Reduction<L,R::M,R::U,R::A,R::B,V>>,Ghost(l):Ghost<L>,Ghost(h):Ghost<Horizon>,Ghost(raw):Ghost<Tape>)
    ->(result:(bool,PublicQueue,P,Vec<u64>))
    requires e==cfg.e,c==cfg.c,coins@==cfg.coins(l,h,raw),words.len()>=h.rounds,
        old(r).past().len()==0,old(r).local()==(cfg.initial)(l),old(r).observer()==(cfg.observer)(l),
        cfg.plan==R::plan(),cfg.publish==R::publish(),
    ensures ({
        let seed=Seed{inner:inner.state(),words:words@};
        let submitted=pe::emitted(cfg.answers(P::game(),l,seed,h,raw));
        &&& result.0==(flip!=cfg.run_once(P::game(),l,seed,h,raw))
        &&& result.1.calls@==submitted
        &&& result.2.invocations().len()==inner.invocations().len()+submitted.len()
        &&& result.3@==words@.take((words.len()-submitted.len()) as int)
    }),
{
    let ghost init=Seed{inner:inner.state(),words:words@};
    let ghost oldlog=inner.invocations();
    assert(r.past() =~= Seq::empty());
    let (mut driver,mut queue)=pe::start(e,c);
    assert(queue.calls@ =~= Seq::empty());
    let mut port=Sealed::new(inner,words);
    let answer=drive(r,&mut driver,&mut queue,&mut port,coins,flip);
    let ghost q=pe::emitted(cfg.answers(P::game(),l,init,h,raw));
    assert(answer==(flip!=cfg.run_once(P::game(),l,init,h,raw)));
    assert(queue.calls@ =~= q);
    assert(port.invocations().len()==oldlog.len()+q.len());
    assert(port.state().words==init.words.take((init.words.len()-q.len()) as int));
    let (inner,unused)=port.into_parts();
    (answer,queue,inner,unused)
}

// An executable instance supplies local setup and the causal per-round word
// algorithm. Neither entry receives challenger data, a challenge bit, or any
// part of the local fair string beyond the current round.
pub trait Builder<L,V>:Machine<P=Visible<V>>{
    type Local:?Sized;
    spec fn seed(l:&Self::Local)->L;
    spec fn config()->Reduction<L,Self::M,Self::U,Self::A,Self::B,V>;
    fn start(l:&Self::Local)->(r:Self) where Self:Sized
        ensures r.past().len()==0,r.local()==(Self::config().initial)(Self::seed(l)),r.observer()==(Self::config().observer)(Self::seed(l)),
            Self::plan()==Self::config().plan,Self::publish()==Self::config().publish;
    fn word(l:&Self::Local,i:usize,prefix:&[bool])->(c:u64)
        ensures c==(Self::config().draw)(Self::seed(l),i as int,prefix@);
}
pub fn from_fair_bits<L,V,R:Builder<L,V>,P:PacketPort>(l:&R::Local,port:P,words:Vec<u64>,e:usize,c:usize,
    rounds:usize,width:usize,bits:&[bool],flip:bool)->(out:(bool,PublicQueue,P,Vec<u64>))
    requires e==R::config().e,c==R::config().c,words.len()>=rounds,bits.len()==rounds as nat*width as nat,
    ensures ({
        let h=Horizon{rounds:rounds as nat,bits_per_round:width as nat};
        let d=R::config();let s=Seed{inner:port.state(),words:words@};
        let log=pe::emitted(d.answers(P::game(),R::seed(l),s,h,bits@));
        &&& out.0==(flip!=d.run_once(P::game(),R::seed(l),s,h,bits@))
        &&& out.1.calls@==log && out.2.invocations().len()==port.invocations().len()+log.len()
        &&& out.3@==words@.take((words.len()-log.len()) as int)
    }),
{
    let mut machine=R::start(l);let mut coins:Vec<u64>=Vec::new();let mut end=0usize;
    let ghost h=Horizon{rounds:rounds as nat,bits_per_round:width as nat};let ghost d=R::config();
    for i in 0..rounds
        invariant h.rounds==rounds,h.bits_per_round==width,bits.len()==rounds as nat*width as nat,
            d==R::config(),coins.len()==i,end as nat==i as nat*width as nat,
            forall|j:int|0<=j<i ==> (#[trigger]coins@[j])==d.coins(R::seed(l),h,bits@)[j],
    {
        proof {
            assert((i as int+1)*width as int==end as int+width as int) by(nonlinear_arith)
                requires end as int==i as int*width as int;
            vstd::arithmetic::mul::lemma_mul_inequality(i as int+1,rounds as int,width as int);
        }
        end=end+width;let prefix=&bits[..end];
        assert(prefix@ =~= bits@.take((i as int+1)*width as int));
        let coin=R::word(l,i,prefix);
        assert(coin==d.coins(R::seed(l),h,bits@)[i as int]);coins.push(coin);
    }
    assert(coins@ =~= d.coins(R::seed(l),h,bits@));
    sampled_run(&mut machine,port,words,e,c,coins.as_slice(),flip,Ghost(d),Ghost(R::seed(l)),Ghost(h),Ghost(bits@))
}

pub open spec fn product<L,G>(local:Law<L>,secret:Law<Seed<G>>)->Law<(L,Seed<G>)>
    decreases local.len(),
{
    if local.len()==0{Seq::empty()}else{
        let (l,w)=local.last();
        product(local.drop_last(),secret)+trial_sampling::copies(pushforward(secret,|s:Seed<G>|(l,s)),w)
    }
}
proof fn append<X>(a:Law<X>,b:Law<X>,f:spec_fn(X)->nat)
    ensures expectation(a+b,f)==expectation(a,f)+expectation(b,f),decreases b.len(),
{
    if b.len()==0{assert(a+b =~= a);}else{assert((a+b).drop_last() =~= a+b.drop_last());append(a,b.drop_last(),f);}
}
proof fn scaled<X>(xs:Law<X>,w:nat,f:spec_fn(X)->nat)
    ensures expectation(trial_sampling::copies(xs,w),f)==w*expectation(xs,f),decreases xs.len(),
{
    if xs.len()>0{
        let earlier=xs.drop_last();let (x,q)=xs.last();let p=trial_sampling::copies(xs,w);
        assert(p.drop_last() =~= trial_sampling::copies(earlier,w));scaled(earlier,w,f);
        assert(w*(expectation(earlier,f)+q*f(x))==w*expectation(earlier,f)+(w*q)*f(x))by(nonlinear_arith);
    }else{assert(w*0nat==0)by(nonlinear_arith);}
}
pub proof fn separate<L,G>(ls:Law<L>,gs:Law<Seed<G>>,f:spec_fn((L,Seed<G>))->nat)
    ensures expectation(product(ls,gs),f)==expectation(ls,|l:L|expectation(gs,|s:Seed<G>| f((l,s)))),
    decreases ls.len(),
{
    if ls.len()>0 {
        let(l,w)=ls.last();let tag=|s:Seed<G>|(l,s);let added=pushforward(gs,tag);
        append(product(ls.drop_last(),gs),trial_sampling::copies(added,w),f);scaled(added,w,f);
        weighted_push(gs,tag,f);separate(ls.drop_last(),gs,f);
        assert((|s:Seed<G>|f(tag(s))) =~= (|s:Seed<G>|f((l,s))));
    }
}

pub proof fn product_mass<L,G>(ls:Law<L>,gs:Law<Seed<G>>)
    ensures weight(product(ls,gs))==weight(ls)*weight(gs),
{
    let f=|z:(L,Seed<G>)|1nat;
    separate(ls,gs,f);
    let inner=|l:L|expectation(gs,|s:Seed<G>|f((l,s)));
    assert forall|l:L| #[trigger]inner(l)==weight(gs) by{
        finite_oracle::constant(gs,|s:Seed<G>|f((l,s)),1);
    }
    finite_oracle::constant(ls,inner,weight(gs));
    finite_oracle::constant(product(ls,gs),f,1);
}

#[verifier::reject_recursive_types(L)]
#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(U)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(B)]
#[verifier::reject_recursive_types(V)]
pub struct Reduction<L,M,U,A,B,V>{
    pub e:usize,pub c:usize,
    pub initial:spec_fn(L)->M,pub draw:spec_fn(L,int,Tape)->u64,
    pub observer:spec_fn(L)->Strategies<Visible<V>,U,A>,
    pub plan:pe::Plan<M,U,A,u64,B>,pub publish:pe::Publish<B,M,Visible<V>>,
}
impl<L,M,U,A,B,V> Reduction<L,M,U,A,B,V>{
    pub open spec fn sampler<G>(self)->Sampling<(L,Seed<G>),((M,Snapshot),Seed<G>),(u64,u64)>{
        Sampling{initial:|z:(L,Seed<G>)|(((self.initial)(z.0),Snapshot::empty(self.e,self.c)),z.1),
            draw:|z:(L,Seed<G>),i:int,p:Tape|((self.draw)(z.0,i,p),0u64)}
    }
    pub open spec fn strategies<G>(self)->Observer<(L,Seed<G>),Visible<V>,U,A>{
        |z:(L,Seed<G>)|(self.observer)(z.0)
    }
    pub open spec fn coins(self,l:L,h:Horizon,raw:Tape)->Seq<u64>{
        Seq::new(h.rounds,|i:int|(self.draw)(l,i,raw.take((i+1)*h.bits_per_round as int)))
    }
    pub open spec fn run_once<G>(self,game:PacketOracle<G,u64>,l:L,s:Seed<G>,h:Horizon,raw:Tape)->bool{
        let obs=(self.observer)(l);let start=((self.initial)(l),Snapshot::empty(self.e,self.c));
        (obs.test)(run(world(self.plan,self.publish,game),obs.env,obs.host,(start,s),Seq::empty(),tape(self.coins(l,h,raw))))
    }
    pub open spec fn answers<G>(self,game:PacketOracle<G,u64>,l:L,s:Seed<G>,h:Horizon,raw:Tape)->Seq<pe::Answer>{
        let obs=(self.observer)(l);
        shared_bit::queries(pe::prepare(self.plan),pe::finish(self.publish),pe::lift(stream(game)),obs.env,obs.host,
            ((self.initial)(l),Snapshot::empty(self.e,self.c)),s,Seq::empty(),tape(self.coins(l,h,raw)))
    }
    pub proof fn legal<G>(self,game:PacketOracle<G,u64>,l:L,s:Seed<G>,h:Horizon,raw:Tape)
        ensures ({
            let rows=self.answers(game,l,s,h,raw);let q=pe::emitted(rows);
            &&& pe::genuine(rows) && query_driver::unique_lanes(q) && q.len()<=rows.len()<=h.rounds
            &&& forall|ch:Input| #[trigger]query_driver::calls(q,ch)<=query_driver::cap(ch,self.e as nat,self.c as nat)
                && query_driver::calls(q,ch)<=h.rounds
            &&& forall|i:int|0<=i<q.len() ==> #[trigger]query_driver::fits(q[i],self.e as nat,self.c as nat)
            &&& query_driver::traffic_count(q)<=4*query_driver::client_cap(self.e as nat,self.c as nat)+3*self.e
            &&& q.len()<=1+4*query_driver::client_cap(self.e as nat,self.c as nat)+5*self.e
        }),
    {
        let obs=(self.observer)(l);
        pe::adaptive_packet_caps(self.plan,self.publish,stream(game),obs.env,obs.host,(self.initial)(l),s,self.e,self.c,tape(self.coins(l,h,raw)));
    }
    pub open spec fn wins<G>(self,game:PacketOracle<G,u64>,ls:Law<L>,gs:Law<Seed<G>>,h:Horizon,flip:bool)->nat{
        expectation(ls,|l:L|expectation(gs,|s:Seed<G>|expectation(fair(h.bits()),|raw:Tape|
            if flip!=self.run_once(game,l,s,h,raw){1nat}else{0nat})))
    }
    pub open spec fn vote<G>(self,game:PacketOracle<G,u64>,h:Horizon,flip:bool)->spec_fn(((L,Seed<G>),Tape))->nat{
        |z:((L,Seed<G>),Tape)|if flip!=self.run_once(game,z.0.0,z.0.1,h,z.1){1nat}else{0nat}
    }
    pub proof fn observer_mass<G>(self,game:PacketOracle<G,u64>,ls:Law<L>,gs:Law<Seed<G>>,h:Horizon)
        ensures ({
            let common=trials(self.sampler(),self.strategies(),h,product(ls,gs));let w=weight(common);
            let accepted=shared_bit::accepts(world(self.plan,self.publish,game),common);
            &&& self.wins(game,ls,gs,h,false)==accepted
            &&& self.wins(game,ls,gs,h,true)+accepted==w
        }),
    {
        let set=product(ls,gs);let tix=tickets(set,h.bits());
        let trial=|z:((L,Seed<G>),Tape)|sample(self.sampler(),self.strategies(),h,z.0,z.1);
        let common=trials(self.sampler(),self.strategies(),h,set);
        let wr=world(self.plan,self.publish,game);
        let test=|t:Trial<((M,Snapshot),Seed<G>),(u64,u64),Visible<V>,U,A>|bit(wr,t);
        let go=|z:(L,Seed<G>),b:Tape|self.run_once(game,z.0,z.1,h,b);
        weighted_push(tix,trial,test);
        assert forall|z:((L,Seed<G>),Tape)| #[trigger]test(trial(z))==(if go(z.0,z.1){1nat}else{0nat}) by {
            assert(trial(z).tape =~= tape(self.coins(z.0.0,h,z.1)));
        }
        let total=|flip:bool|expectation(tix,self.vote(game,h,flip));
        assert forall|flip:bool| #[trigger] total(flip)==self.wins(game,ls,gs,h,flip) by {
            let f=self.vote(game,h,flip);
            let by_seed=|z:(L,Seed<G>)|expectation(fair(h.bits()),|b:Tape| f((z,b)));
            trial_sampling::ticket_sum(set,h.bits(),f);separate(ls,gs,by_seed);
            let per=|l:L|expectation(gs,|s:Seed<G>|by_seed((l,s)));
            assert forall|l:L| #[trigger]per(l)==expectation(gs,|s:Seed<G>|expectation(fair(h.bits()),|raw:Tape|
                if flip!=self.run_once(game,l,s,h,raw){1nat}else{0nat})) by {
                assert forall|s:Seed<G>| #[trigger]by_seed((l,s))==expectation(fair(h.bits()),|raw:Tape|
                    if flip!=self.run_once(game,l,s,h,raw){1nat}else{0nat}) by {
                    assert((|b:Tape|f(((l,s),b))) =~= (|raw:Tape| if flip!=self.run_once(game,l,s,h,raw){1nat}else{0nat}));
                }
                finite_oracle::agree(gs,|s:Seed<G>|by_seed((l,s)),|s:Seed<G>|expectation(fair(h.bits()),|raw:Tape|
                    if flip!=self.run_once(game,l,s,h,raw){1nat}else{0nat}));
            }
            finite_oracle::agree(ls,per,|l:L|expectation(gs,|s:Seed<G>|expectation(fair(h.bits()),|raw:Tape|
                if flip!=self.run_once(game,l,s,h,raw){1nat}else{0nat})));
        }
        let direct=|z:((L,Seed<G>),Tape)|if go(z.0,z.1){1nat}else{0nat};
        finite_oracle::agree(tix,|z:((L,Seed<G>),Tape)|test(trial(z)),direct);
        let predicate=|z:((L,Seed<G>),Tape)|go(z.0,z.1);
        complements(tix,predicate);
        assert(common==pushforward(tix,trial));
        let inverse=|z:((L,Seed<G>),Tape)|if !go(z.0,z.1){1nat}else{0nat};
        assert((|z:((L,Seed<G>),Tape)|if predicate(z){1nat}else{0nat}) =~= direct);
        assert((|z:((L,Seed<G>),Tape)|if !predicate(z){1nat}else{0nat}) =~= inverse);
        assert(self.vote(game,h,false) =~= direct);
        assert(self.vote(game,h,true) =~= inverse);
        assert(total(false)==expectation(tix,direct));assert(total(true)==expectation(tix,inverse));
        assert(expectation(tix,direct)+expectation(tix,inverse)==weight(tix));
        assert(shared_bit::accepts(wr,common)==expectation(common,test));
        assert(expectation(common,test)==expectation(tix,|z:((L,Seed<G>),Tape)|test(trial(z))));
        assert(expectation(tix,direct)==shared_bit::accepts(wr,common));
        assert(total(true)==self.wins(game,ls,gs,h,true) && total(false)==self.wins(game,ls,gs,h,false));
    }
}
proof fn complements<X>(xs:Law<X>,p:spec_fn(X)->bool)
    ensures expectation(xs,|v:X|if p(v){1nat}else{0nat})+expectation(xs,|v:X|if !p(v){1nat}else{0nat})==weight(xs),
    decreases xs.len(),
{
    if xs.len()>0 {complements(xs.drop_last(),p);if p(xs.last().0){}else{}}
}
pub open spec fn peak<X>(xs:Law<X>,f:spec_fn(X)->nat)->nat decreases xs.len(){
    if xs.len()==0 {0} else {let (x,w)=xs.last();let earlier=peak(xs.drop_last(),f);
        if w>0 && f(x)>earlier {f(x)}else{earlier}}
}
proof fn peak_bound<X>(xs:Law<X>,f:spec_fn(X)->nat,cap:nat)
    requires forall|x:X| #[trigger]f(x)<=cap,
    ensures peak(xs,f)<=cap,
        forall|i:int|0<=i<xs.len() && xs[i].1>0 ==> #[trigger]f(xs[i].0)<=peak(xs,f),
        peak(xs,f)>0 ==> exists|i:int|0<=i<xs.len() && xs[i].1>0 && #[trigger]f(xs[i].0)==peak(xs,f),
    decreases xs.len(),
{
    if xs.len()>0{
        let p=xs.drop_last();let(x,w)=xs.last();peak_bound(p,f,cap);
        assert forall|i:int|0<=i<xs.len() && xs[i].1>0 implies #[trigger] f(xs[i].0)<=peak(xs,f) by{
            if i<p.len(){assert(p[i]==xs[i]);}
        }
        if peak(xs,f)>0 {
            if w>0 && f(x)>peak(p,f){assert(xs[xs.len()-1]==(x,w));}
            else {let i=choose|i:int|0<=i<p.len() && p[i].1>0 && #[trigger]f(p[i].0)==peak(p,f);assert(xs[i]==p[i]);}
        }
    }
}
impl<L,M,U,A,B,V> Reduction<L,M,U,A,B,V>{
    pub open spec fn channel<G>(self,g:PacketOracle<G,u64>,z:((L,Seed<G>),Tape),h:Horizon,ch:Input)->nat{
        query_driver::calls(pe::emitted(self.answers(g,z.0.0,z.0.1,h,z.1)),ch)
    }
    pub open spec fn channel_max<G>(self,g0:PacketOracle<G,u64>,g1:PacketOracle<G,u64>,ls:Law<L>,gs:Law<Seed<G>>,h:Horizon,ch:Input)->nat {
        let xs=tickets(product(ls,gs),h.bits());
        peak(xs,|z:((L,Seed<G>),Tape)| {let x=self.channel(g0,z,h,ch);let y=self.channel(g1,z,h,ch);if x>y{x}else{y}})
    }
    pub proof fn channel_budget<G>(self,g0:PacketOracle<G,u64>,g1:PacketOracle<G,u64>,ls:Law<L>,gs:Law<Seed<G>>,h:Horizon,ch:Input)
        ensures ({
            let xs=tickets(product(ls,gs),h.bits());let bound=self.channel_max(g0,g1,ls,gs,h,ch);
            &&& bound<=query_driver::cap(ch,self.e as nat,self.c as nat) && bound<=h.rounds
            &&& forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 ==> self.channel(g0,xs[i].0,h,ch)<=bound && self.channel(g1,xs[i].0,h,ch)<=bound
            &&& bound>0 ==> exists|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 &&
                (self.channel(g0,xs[i].0,h,ch)==bound || self.channel(g1,xs[i].0,h,ch)==bound)
        }),
    {
        let xs=tickets(product(ls,gs),h.bits());let cap=query_driver::cap(ch,self.e as nat,self.c as nat);
        let f=|z:((L,Seed<G>),Tape)|{let x=self.channel(g0,z,h,ch);let y=self.channel(g1,z,h,ch);if x>y{x}else{y}};
        assert forall|z:((L,Seed<G>),Tape)| #[trigger]f(z)<=cap && f(z)<=h.rounds by{
            self.legal(g0,z.0.0,z.0.1,h,z.1);self.legal(g1,z.0.0,z.0.1,h,z.1);
        }
        peak_bound(xs,f,cap);peak_bound(xs,f,h.rounds);
        let bound=self.channel_max(g0,g1,ls,gs,h,ch);assert(bound==peak(xs,f));
        assert forall|i:int|0<=i<xs.len() && (#[trigger]xs[i]).1>0 implies self.channel(g0,xs[i].0,h,ch)<=bound && self.channel(g1,xs[i].0,h,ch)<=bound by {
            assert(f(xs[i].0)<=bound);
        }
        if peak(xs,f)>0 {
            let i=choose|i:int|0<=i<xs.len() && xs[i].1>0 && #[trigger]f(xs[i].0)==peak(xs,f);
            assert(self.channel(g0,xs[i].0,h,ch)==bound||self.channel(g1,xs[i].0,h,ch)==bound);
            assert(exists|j:int|0<=j<xs.len() && (#[trigger]xs[j]).1>0 &&
                (self.channel(g0,xs[j].0,h,ch)==bound||self.channel(g1,xs[j].0,h,ch)==bound));

        }
    }
    // With equal prior challenge bits, correct guesses and complemented guesses
    // are measured over 2W tickets. Each reduction runs the same observer.
    pub open spec fn correct<G>(self,g0:PacketOracle<G,u64>,g1:PacketOracle<G,u64>,ls:Law<L>,gs:Law<Seed<G>>,h:Horizon,flip:bool)->nat{
        self.wins(g0,ls,gs,h,!flip)+self.wins(g1,ls,gs,h,flip)
    }
    pub proof fn application<S,R,C,T,G>(self,
        left:joint_bound::Plan<(L,Seed<G>),S,((M,Snapshot),Seed<G>),C,(u64,u64),V,U,A>,
        right:joint_bound::Plan<(L,Seed<G>),R,((M,Snapshot),Seed<G>),T,(u64,u64),V,U,A>,
        g0:PacketOracle<G,u64>,g1:PacketOracle<G,u64>,ls:Law<L>,gs:Law<Seed<G>>,h:Horizon,eps:nat)
        requires ({
            let setup=product(ls,gs);let mass=weight(trials(self.sampler(),self.strategies(),h,setup));
            &&& weight(setup)>0
            &&& forall|j:int|0<=j<gs.len() && (#[trigger]gs[j]).1>0 ==> gs[j].0.words.len()>=h.rounds
            &&& left.arm.width==h.bits_per_round && right.arm.width==h.bits_per_round
            &&& left.arm.observer==self.strategies() && right.arm.observer==self.strategies()
            &&& left.arm.game==self.sampler() && right.arm.game==self.sampler()
            &&& left.arm.right==world(self.plan,self.publish,g0) && right.arm.right==world(self.plan,self.publish,g1)
            &&& forall|k:nat| k<h.rounds ==> #[trigger]left.ready(setup,k)
            &&& forall|k:nat| k<h.rounds ==> #[trigger]right.ready(setup,k)
            &&& self.correct(g0,g1,ls,gs,h,false)<=mass+eps && self.correct(g0,g1,ls,gs,h,true)<=mass+eps
        }),
        ensures ({
            let setup=product(ls,gs);let a=left.arm;let b=right.arm;
            let live=trials(a.source,a.observer,h,setup);let ideal=trials(b.source,b.observer,h,setup);
            let x=shared_bit::accepts(a.left,live);let y=shared_bit::accepts(b.left,ideal);let W=weight(live);
            let cost=left.limit(setup,h.rounds)+eps+right.limit(setup,h.rounds);
            &&& W==weight(ideal) && W==weight(setup)*finite_oracle::power(2,h.bits()) && W>0
            &&& x<=y+cost && y<=x+cost && guess(x,y,W)<=W+cost && guess(y,x,W)<=W+cost
            &&& forall|ch:Input| #[trigger]self.channel_max(g0,g1,ls,gs,h,ch)<=query_driver::cap(ch,self.e as nat,self.c as nat)
        }),
    {
        let setup=product(ls,gs);let common=trials(self.sampler(),self.strategies(),h,setup);
        let x=shared_bit::accepts(left.arm.right,common);let y=shared_bit::accepts(right.arm.right,common);let W=weight(common);
        self.observer_mass(g0,ls,gs,h);self.observer_mass(g1,ls,gs,h);
        assert(self.correct(g0,g1,ls,gs,h,false)==guess(x,y,W));assert(self.correct(g0,g1,ls,gs,h,true)==guess(y,x,W));
        assert(guess(x,y,W)+guess(y,x,W)==2*W);
        joint_bound::application(left,right,pe::prepare(self.plan),pe::finish(self.publish),pe::lift(stream(g0)),pe::lift(stream(g1)),setup,h.rounds,eps);
        assert forall|ch:Input| #[trigger]self.channel_max(g0,g1,ls,gs,h,ch)<=query_driver::cap(ch,self.e as nat,self.c as nat) by{
            self.channel_budget(g0,g1,ls,gs,h,ch);
        }
    }
}

}
}
