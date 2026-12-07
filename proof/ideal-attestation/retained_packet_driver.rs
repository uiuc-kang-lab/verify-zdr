// Continue the same mutable scheduler, public queue, and sealed challenger.
pub mod retained_packet_driver {
use super::*;
use causal_coin_tree::{Tape,fair,fair_support};
use header_round::Visible;
use packet_environment::{self as pe,PacketPort,PacketOracle,Plan,Publish,Answer,Wire};
use packet_reduction::{Builder,Machine,Reduction,Seed,Sealed,stream,tape,world};
use query_driver::{Action,Call,Command,Driver,Input,PublicQueue,Snapshot};
use trial_sampling::{Horizon,Observer,Sampling,Strategies,sample,tickets,trials,ticket_sum};
use unconditioned_packet::{replay,witnessed};
verus! {
pub struct Terminal<M,G>{pub local:M,pub snapshot:Snapshot,pub secret:Seed<G>,pub commands:Seq<Command>}
pub open spec fn trace<M,U,A,B,P,G>(plan:Plan<M,U,A,u64,B>,publish:Publish<B,M,P>,port:PacketOracle<G,u64>,
    obs:Strategies<P,U,A>,m:M,s:Snapshot,g:Seed<G>,hist:History<P>,coins:Seq<(u64,u64)>)->Terminal<M,G> decreases coins.len() {
    if coins.len()==0 || (obs.env)(hist).is_none(){Terminal{local:m,snapshot:s,secret:g,commands:Seq::empty()}}else{
        let cmd=(obs.env)(hist).unwrap();let act=(obs.host)(host_history(hist),cmd.1);
        let (b,order,data)=plan(m,cmd.0,act,coins[0].0);let (next,action)=s.eval(order);
        let (secret,reply)=pe::lift(stream(port))(g,pe::wire(action,data),coins[0].1);
        let (local,public,private)=publish(b,action,reply);let h=hist.push(Round{signal:cmd.1,public,private});
        let rest=trace(plan,publish,port,obs,local,next,secret,h,coins.skip(1));
        Terminal{commands:seq![order]+rest.commands,..rest}
    }
}
pub open spec fn answers<M,U,A,B,P,G>(plan:Plan<M,U,A,u64,B>,publish:Publish<B,M,P>,port:PacketOracle<G,u64>,
    obs:Strategies<P,U,A>,m:M,s:Snapshot,g:Seed<G>,hist:History<P>,coins:Seq<(u64,u64)>)->Seq<Answer>{
    shared_bit::queries(pe::prepare(plan),pe::finish(publish),pe::lift(stream(port)),obs.env,obs.host,(m,s),g,hist,coins)
}
pub open spec fn wires(rows:Seq<Answer>)->Seq<Wire> decreases rows.len(){
    if rows.len()==0{Seq::empty()}else{let rest=wires(rows.skip(1));match rows[0].0{None=>rest,Some(w)=>seq![w]+rest}}
}
pub open spec fn calls(ws:Seq<Wire>)->Seq<Call>{ws.map(|_:int,w:Wire|w.call)}
pub proof fn projection(rows:Seq<Answer>)
    ensures calls(wires(rows))==pe::emitted(rows),pe::emitted(rows).len()<=rows.len(),decreases rows.len(),
{
    if rows.len()>0{
        let rest=rows.skip(1);projection(rest);
        if let Some(w)=rows[0].0{
            assert(wires(rows)==seq![w]+wires(rest));
            assert(calls(wires(rows)) =~= seq![w.call]+calls(wires(rest)));
        }
    }else{assert(calls(wires(rows)).len()==0);}
}
pub proof fn append_wires(p:Seq<Wire>,s:Seq<Wire>) ensures calls(p+s)==calls(p)+calls(s), {
    assert(calls(p+s) =~= calls(p)+calls(s));
}
// Once the live prefix has supplied the snapshot and queue, its suffix has an
// actual sequence of adaptive commands. No retrospective trace witness is assumed.
pub proof fn follows<M,U,A,B,P,G>(plan:Plan<M,U,A,u64,B>,publish:Publish<B,M,P>,port:PacketOracle<G,u64>,
    obs:Strategies<P,U,A>,m:M,s:Snapshot,g:Seed<G>,hist:History<P>,coins:Seq<(u64,u64)>,prior:Seq<Call>)
    ensures ({let rows=answers(plan,publish,port,obs,m,s,g,hist,coins);let t=trace(plan,publish,port,obs,m,s,g,hist,coins);
        &&& replay(s,prior,t.commands)==(t.snapshot,prior+pe::emitted(rows))
        &&& t.commands.len()==rows.len() && rows.len()<=coins.len() && pe::genuine(rows) }),decreases coins.len(),
{
    if coins.len()==0 || (obs.env)(hist).is_none(){assert(prior+Seq::<Call>::empty() =~= prior);}
    else{
        let cmd=(obs.env)(hist).unwrap();let act=(obs.host)(host_history(hist),cmd.1);
        let(b,order,data)=plan(m,cmd.0,act,coins[0].0);let(next,action)=s.eval(order);
        let packet=pe::wire(action,data);let(ng,reply)=pe::lift(stream(port))(g,packet,coins[0].1);
        let(nm,vis,privs)=publish(b,action,reply);let h=hist.push(Round{signal:cmd.1,public:vis,private:privs});
        let q=if let Action::Forward(c)=action{prior.push(c)}else{prior};
        let rest=answers(plan,publish,port,obs,nm,next,ng,h,coins.skip(1));
        let tail=trace(plan,publish,port,obs,nm,next,ng,h,coins.skip(1));
        let rows=answers(plan,publish,port,obs,m,s,g,hist,coins);let t=trace(plan,publish,port,obs,m,s,g,hist,coins);
        follows(plan,publish,port,obs,nm,next,ng,h,coins.skip(1),q);
        assert(t.commands==seq![order]+tail.commands);assert(t.commands.skip(1) =~= tail.commands);
        assert(rows==seq![(packet,reply)]+rest);assert(rows.skip(1) =~= rest);
        assert(prior+pe::emitted(rows) =~= q+pe::emitted(rest));
        assert forall|i:int|0<=i<rows.len() implies match (#[trigger]rows[i]).0{
            None=>rows[i].1.is_none(),Some(w)=>w.address==pe::destination(w.call)
        } by {if i>0{assert(rows[i]==rest[i-1]);}}
    }
}
pub proof fn append_replay(s:Snapshot,q:Seq<Call>,past:Seq<Command>,future:Seq<Command>)
    ensures ({let cut=replay(s,q,past);replay(s,q,past+future)==replay(cut.0,cut.1,future)}),decreases past.len(),
{
    if past.len()==0{assert(past+future =~= future);}
    else{let (next,a)=s.eval(past[0]);let newq=if let Action::Forward(c)=a{q.push(c)}else{q};
        assert((past+future)[0]==past[0]);assert((past+future).skip(1) =~= past.skip(1)+future);
        append_replay(next,newq,past.skip(1),future);}
}
pub proof fn global_trace<M,U,A,B,P,G>(plan:Plan<M,U,A,u64,B>,publish:Publish<B,M,P>,port:PacketOracle<G,u64>,
    obs:Strategies<P,U,A>,m:M,s:Snapshot,g:Seed<G>,hist:History<P>,coins:Seq<(u64,u64)>,prior:Seq<Call>,past:Seq<Command>,e:usize,c:usize)
    requires replay(Snapshot::empty(e,c),Seq::empty(),past)==(s,prior),
    ensures ({let t=trace(plan,publish,port,obs,m,s,g,hist,coins);let log=prior+pe::emitted(answers(plan,publish,port,obs,m,s,g,hist,coins));
        &&& replay(Snapshot::empty(e,c),Seq::empty(),past+t.commands)==(t.snapshot,log) && witnessed(e,c,log) }),
{
    follows(plan,publish,port,obs,m,s,g,hist,coins,prior);
    let t=trace(plan,publish,port,obs,m,s,g,hist,coins);let cmds=past+t.commands;let log=prior+pe::emitted(answers(plan,publish,port,obs,m,s,g,hist,coins));
    append_replay(Snapshot::empty(e,c),Seq::empty(),past,t.commands);
    assert(replay(Snapshot::empty(e,c),Seq::empty(),cmds).1==log);
}
pub type Start<L,G>=(L,Snapshot,Seed<G>);
pub open spec fn sampler<L,M,U,A,B,V,G>(cfg:Reduction<L,M,U,A,B,V>)->Sampling<Start<L,G>,((M,Snapshot),Seed<G>),(u64,u64)>{
    Sampling{initial:|z:Start<L,G>|(((cfg.initial)(z.0),z.1),z.2),draw:|z:Start<L,G>,i:int,b:Tape|((cfg.draw)(z.0,i,b),0u64)}
}
pub open spec fn observer<L,M,U,A,B,V,G>(cfg:Reduction<L,M,U,A,B,V>)->Observer<Start<L,G>,Visible<V>,U,A>{
    |z:Start<L,G>|(cfg.observer)(z.0)
}
pub open spec fn vote<L,M,U,A,B,V,G>(cfg:Reduction<L,M,U,A,B,V>,g:PacketOracle<G,u64>,z:Start<L,G>,h:Horizon,raw:Tape)->bool{
    let obs=(cfg.observer)(z.0);let m=(cfg.initial)(z.0);
    (obs.test)(run(world(cfg.plan,cfg.publish,g),obs.env,obs.host,((m,z.1),z.2),Seq::empty(),tape(cfg.coins(z.0,h,raw))))
}
pub proof fn law<L,M,U,A,B,V,G>(cfg:Reduction<L,M,U,A,B,V>,g:PacketOracle<G,u64>,starts:Law<Start<L,G>>,h:Horizon)
    ensures ({let rows=trials(sampler(cfg),observer(cfg),h,starts);let game=world(cfg.plan,cfg.publish,g);
        &&& weight(rows)==weight(starts)*finite_oracle::power(2,h.bits())
        &&& shared_bit::accepts(game,rows)==expectation(starts,|z:Start<L,G>|expectation(fair(h.bits()),|b:Tape|if vote(cfg,g,z,h,b){1nat}else{0}))
    }),
{
    let pts=tickets(starts,h.bits());let make=|z:(Start<L,G>,Tape)|sample(sampler(cfg),observer(cfg),h,z.0,z.1);
    let game=world(cfg.plan,cfg.publish,g);let f=|t:Trial<((M,Snapshot),Seed<G>),(u64,u64),Visible<V>,U,A>|bit(game,t);
    let rows=trials(sampler(cfg),observer(cfg),h,starts);let moved=|z:(Start<L,G>,Tape)|f(make(z));
    let direct=|z:(Start<L,G>,Tape)|if vote(cfg,g,z.0,h,z.1){1nat}else{0nat};
    assert forall|z:(Start<L,G>,Tape)|#[trigger]moved(z)==direct(z) by{assert(make(z).tape =~= tape(cfg.coins(z.0.0,h,z.1)));}
    weighted_push(pts,make,f);finite_oracle::agree(pts,moved,direct);ticket_sum(starts,h.bits(),direct);
    let a=|z:Start<L,G>|expectation(fair(h.bits()),|b:Tape|direct((z,b)));
    let b=|z:Start<L,G>|expectation(fair(h.bits()),|r:Tape|if vote(cfg,g,z,h,r){1nat}else{0nat});
    assert forall|z:Start<L,G>|#[trigger]a(z)==b(z) by{
        assert((|r:Tape|direct((z,r))) =~= (|r:Tape|if vote(cfg,g,z,h,r){1nat}else{0nat}));
    }
    finite_oracle::agree(starts,a,b);assert(shared_bit::accepts(game,rows)==expectation(rows,f));assert(expectation(rows,f)==expectation(pts,moved));
    let one=|_:Trial<((M,Snapshot),Seed<G>),(u64,u64),Visible<V>,U,A>|1nat;weighted_push(pts,make,one);
    finite_oracle::constant(rows,one,1);finite_oracle::constant(pts,|z:(Start<L,G>,Tape)|one(make(z)),1);
    trial_sampling::ticket_weight(starts,h.bits());fair_support(h.bits());
}
pub fn resume<L,V,R:Builder<L,V>,P:PacketPort>(
    local:&R::Local,d:&mut Driver,q:&mut PublicQueue,port:&mut Sealed<P>,rounds:usize,width:usize,raw:&[bool],flip:bool)->(out:bool)
    requires old(d).valid(),old(d).snapshot().accounts(old(q).calls@),calls(old(port).invocations())==old(q).calls@,
        old(port).state().words.len()>=rounds,raw.len()==rounds as nat*width as nat,
    ensures ({
        let cfg=R::config();let l=R::seed(local);let h=Horizon{rounds:rounds as nat,bits_per_round:width as nat};
        let start=old(d).snapshot();let g=old(port).state();let obs=(cfg.observer)(l);let m=(cfg.initial)(l);
        let saved=old(q).calls@;let coins=tape(cfg.coins(l,h,raw@));
        let t=trace(cfg.plan,cfg.publish,P::game(),obs,m,start,g,Seq::empty(),coins);
        let rows=answers(cfg.plan,cfg.publish,P::game(),obs,m,start,g,Seq::empty(),coins);
        let log=final(q).calls@;
        &&& out==(flip!=vote(cfg,P::game(),(l,start,g),h,raw@))
        &&& final(d).valid() && final(d).snapshot()==t.snapshot && final(port).state()==t.secret
        &&& final(port).invocations()==old(port).invocations()+wires(rows) && log==saved+pe::emitted(rows)
        &&& calls(final(port).invocations())==log && final(d).snapshot().accounts(log)
        &&& final(port).state().words==g.words.take((g.words.len()-pe::emitted(rows).len()) as int)
        &&& replay(start,saved,t.commands)==(t.snapshot,log) && pe::genuine(rows)
        &&& query_driver::unique_lanes(log) && pe::emitted(rows).len()<=rows.len()<=rounds
        &&& forall|ch:Input|#[trigger]query_driver::calls(log,ch)<=query_driver::cap(ch,start.epochs_limit(),start.attempts_limit())
        &&& forall|i:int|0<=i<log.len() ==> query_driver::fits(#[trigger]log[i],start.epochs_limit(),start.attempts_limit())
    }),
{
    let ghost s=d.snapshot();let ghost g=port.state();let ghost prior=q.calls@;let ghost packets=port.invocations();
    let ghost cfg=R::config();let ghost l=R::seed(local);let ghost obs=(cfg.observer)(l);let ghost m=(cfg.initial)(l);
    let ghost h=Horizon{rounds:rounds as nat,bits_per_round:width as nat};
    let mut r=R::start(local);let mut coins=Vec::new();let mut end=0usize;
    for i in 0..rounds
        invariant h.rounds==rounds,h.bits_per_round==width,raw.len()==rounds as nat*width as nat,
            cfg==R::config(),l==R::seed(local),coins.len()==i,end as nat==i as nat*width as nat,
            forall|j:int|0<=j<i ==> (#[trigger]coins@[j])==cfg.coins(l,h,raw@)[j],
    {
        proof{assert((i as int+1)*width as int==end as int+width as int) by(nonlinear_arith)
                requires end as int==i as int*width as int;
            vstd::arithmetic::mul::lemma_mul_inequality(i as int+1,rounds as int,width as int);}
        end=end+width;let prefix=&raw[..end];assert(prefix@ =~= raw@.take((i as int+1)*width as int));
        let word=R::word(local,i,prefix);assert(word==cfg.coins(l,h,raw@)[i as int]);coins.push(word);
    }
    assert(coins@ =~= cfg.coins(l,h,raw@));assert(r.past() =~= Seq::empty());let ghost blocks=tape(coins@);
    let out=packet_reduction::drive(&mut r,d,q,port,coins.as_slice(),flip);
    proof{
        let t=trace(cfg.plan,cfg.publish,P::game(),obs,m,s,g,Seq::empty(),blocks);
        let rows=answers(cfg.plan,cfg.publish,P::game(),obs,m,s,g,Seq::empty(),blocks);
        follows(cfg.plan,cfg.publish,P::game(),obs,m,s,g,Seq::empty(),blocks,prior);
        unconditioned_packet::replayed(s,prior,t.commands);projection(rows);append_wires(packets,wires(rows));
        assert(d.snapshot()==t.snapshot && port.state()==t.secret);assert(q.calls@==prior+pe::emitted(rows));
        assert(port.invocations()==packets+wires(rows));assert(calls(port.invocations())==q.calls@);assert(t.snapshot.accounts(q.calls@));
        assert(pe::emitted(rows).len()<=rows.len() && rows.len()<=rounds);
        assert(out==(flip!=vote(cfg,P::game(),(l,s,g),h,raw@)));
        t.snapshot.limits(q.calls@,q.calls@.len());
        assert(t.snapshot.epochs_limit()==s.epochs_limit() && t.snapshot.attempts_limit()==s.attempts_limit());
    }
    out
}
} }
