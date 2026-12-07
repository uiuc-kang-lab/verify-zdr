//! A receipt-selected guard responder in the joint host and recipient game.
use crate::{isolated_application as app, isolated_stream, joint as j, mailbox_pipe as fifo,
    receipt_time_profile as receipt, staged_joint_view as view, staged_receipt_gate as gate};
use vstd::prelude::*;

verus! {

pub type Request=view::Request<Seq<u8>>;
pub type Release=(Option<bool>,receipt::Stamp);
pub type Public<O>=(receipt::View<O>,O);
pub type Entry<O>=(O,fifo::Return,bool);
pub struct Proposal<O> {pub action:app::Action<O>,pub entry:spec_fn(Release)->Entry<O>}
pub struct Memory<A,O> {
    pub past:Seq<(A,Public<O>)>,pub bit:Option<bool>,pub closed:bool,
}
pub type Proposer<A,O,T>=j::Propose<Memory<A,O>,A,T,Proposal<O>>;
pub struct Private<R,F> {pub core:receipt::Ideal<R>,pub pending:Seq<u8>,pub other:F}
pub type Replies=(Seq<j::PrivateReply>,Seq<j::PrivateReply>);
pub type Aux<F,A,K>=spec_fn(F,Request,A,K)->(F,Replies);

#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(O)]
#[verifier::reject_recursive_types(T)]
#[verifier::reject_recursive_types(F)]
#[verifier::reject_recursive_types(K)]
#[verifier::reject_recursive_types(R)]
pub struct Model<R,F,A,O,K,T> {
    pub owner:j::Address,pub render:view::Render,pub decode:receipt::Decode,
    pub recv:receipt::Receiver<R,A,O,K>,pub eval:app::Eval<K>,pub done:app::Finish<K>,
    pub propose:Proposer<A,O,T>,pub other:Aux<F,A,K>,
}

pub open spec fn available(record:Option<Seq<u8>>,pending:Seq<u8>,decode:receipt::Decode)->Seq<u8> {
    match record {Some(b)=>match decode(b) {Some(text)=>pending+text,None=>pending},None=>pending}
}

pub struct ProtectedRound<R,F> {
    pub core:receipt::Ideal<R>,pub pending:Seq<u8>,pub other:F,pub release:Release,pub surrounding:Replies,
}
pub open spec fn protected_round<R,F,A,O,K,T>(z:Model<R,F,A,O,K,T>,s:Private<R,F>,u:Request,
    a:A,d:Proposal<O>,k:K)->ProtectedRound<R,F> {
    let core=receipt::trusted(z.recv,z.eval,z.done,z.owner)(s.core,u.0,a,d.action,k);
    let other=(z.other)(s.other,u,a,k);
    ProtectedRound{core:core.0,release:core.1,other:other.0,surrounding:other.1,
        pending:available(isolated_stream::handoff(core.2,z.owner),s.pending,z.decode)}
}

pub open spec fn response<O>(entry:Entry<O>,body:Seq<u8>,probe:Option<fifo::Probe>)->Option<fifo::Reply> {
    match probe {
        None=>None,Some(q)=>fifo::row(fifo::Step{metadata:(),result:entry.1,
            pipe:fifo::Snapshot{owner:seq![],appended:body.len()>0,closed:entry.2}},0,body,q).1,
    }
}

pub open spec fn functionality<R,F,A,O,K,T>(z:Model<R,F,A,O,K,T>)
    ->j::Functionality<Private<R,F>,Request,A,Proposal<O>,K,Release> {
    |s:Private<R,F>,u:Request,a:A,d:Proposal<O>,k:K|{
        let f=protected_round(z,s,u,a,d,k);
        let r=response((d.entry)(f.release),f.pending,view::selected(z.owner,u));
        (Private{core:f.core,other:f.other,pending:f.pending.skip(fifo::consumed(r) as int)},f.release,
         f.surrounding.0+view::replies(z.owner,z.render,r)+f.surrounding.1)
    }
}

// Publish the original receipt-time profile fields together with the host
// observation selected by the qualified release. Keep the probe result and
// guard bit inside the functionality unless the chosen host metadata shows them.
pub open spec fn publish<A,O,T>()->j::Publish<Memory<A,O>,A,Proposal<O>,Release,T,Public<O>> {
    |s:Memory<A,O>,a:A,d:Proposal<O>,release:Release,_:T|{
        let bit=receipt::retain(s.bit,release.0);
        let take=d.action.op==app::Op::Receive && bit.is_some() && !s.closed;
        let public=(((d.action.observation,release.0,if take {bit} else {None}),release.1),(d.entry)(release).0);
        (Memory{past:s.past.push((a,public)),bit,closed:s.closed || d.action.op==app::Op::Receive ||
            d.action.op==app::Op::Retire},public)
    }
}
pub open spec fn ideal<R,F,A,O,K,T>(z:Model<R,F,A,O,K,T>)
    ->j::World<(Private<R,F>,Memory<A,O>),(K,T),Public<O>,Request,A> {
    j::ideal(z.propose,functionality(z),publish())
}

pub proof fn private_step<R,F,A,O,K,T>(z:Model<R,F,A,O,K,T>,s:Private<R,F>,t:Private<R,F>,m:Memory<A,O>,
    u:Request,v:Request,a:A,k:K,l:K,coin:T)
    requires protected_round(z,s,u,a,(z.propose)(m,a,coin),k).release==
        protected_round(z,t,v,a,(z.propose)(m,a,coin),l).release,
    ensures ({
        let x=ideal(z)((s,m),u,a,(k,coin));let y=ideal(z)((t,m),v,a,(l,coin));
        &&& x.0.1==y.0.1 && x.1==y.1
        &&& x.0.1.past==m.past.push((a,x.1))
        &&& ({
            let d=(z.propose)(m,a,coin);let f=protected_round(z,s,u,a,d,k);let entry=(d.entry)(f.release);
            &&& x.1.1==entry.0
            &&& x.2==f.surrounding.0+view::replies(z.owner,z.render,
                response(entry,f.pending,view::selected(z.owner,u)))+f.surrounding.1
        })
    })
{
    j::simulator_inputs(z.propose,functionality(z),publish(),s,t,m,u,v,a,k,l,coin);
}

pub proof fn other_address<R,F,A,O,K,T>(z:Model<R,F,A,O,K,T>,s:Private<R,F>,m:Memory<A,O>,
    u:Request,a:A,k:K,t:T)
    requires view::selected(z.owner,u).is_none(),
    ensures ({
        let f=protected_round(z,s,u,a,(z.propose)(m,a,t),k);
        let x=ideal(z)((s,m),u,a,(k,t));
        &&& x.0.0.pending==f.pending
        &&& x.2==f.surrounding.0+f.surrounding.1
    })
{
    let f=protected_round(z,s,u,a,(z.propose)(m,a,t),k);
    assert(f.pending.skip(0) =~= f.pending);
    assert(f.surrounding.0+Seq::<j::PrivateReply>::empty() =~= f.surrounding.0);
}

pub struct Kernel<O> {
    pub public:Public<O>,pub surrounding:Replies,pub result:fifo::Return,
    pub body:Seq<u8>,pub cursor:nat,pub state:gate::Writers,
    pub initial:Set<nat>,pub writer:nat,pub guard:nat,pub changes:Seq<gate::PipeChange>,
}
pub type Backend<S,A,O,C>=spec_fn(S,Request,A,C)->(S,Kernel<O>);
pub open spec fn live<O>(d:Kernel<O>)->Set<nat> {
    gate::references(d.initial.insert(d.guard),d.writer,d.guard,d.changes)
}
pub open spec fn deployed<S,A,O,C>(owner:j::Address,backend:Backend<S,A,O,C>,render:view::Render)
    ->j::World<S,C,Public<O>,Request,A> {
    |s:S,u:Request,a:A,c:C|{
        let (next,d)=backend(s,u,a,c);
        let pipe=fifo::Snapshot{closed:live(d)==Set::<nat>::empty(),..gate::sampled_pipe(d.state)};
        let r=match view::selected(owner,u) {
            None=>None,Some(q)=>fifo::row(fifo::Step{metadata:(),result:d.result,pipe},d.cursor,d.body,q).1,
        };
        (next,d.public,d.surrounding.0+view::replies(owner,render,r)+d.surrounding.1)
    }
}

// After kernel publication, compare precisely what this operation samples.
// The guard's retirement can precede the last writer's close. A count or a
// positive byte read cannot expose that discrepancy; an ordinary poll can.
pub open spec fn payload_sample<O>(d:Kernel<O>,body:Seq<u8>,e:Entry<O>,q:fifo::Probe)->bool {
    let n=(d.body.len()-d.cursor) as nat;let m=body.len();
    let closed=live(d)==Set::<nat>::empty();
    &&& d.state.stage.write_time.is_some() && d.cursor<=d.body.len()
    &&& match d.result {
        fifo::Return::Ordinary(limit)=>match fifo::effective(q,limit) {
            fifo::Probe::Count=>n==m,
            fifo::Probe::Poll=>(n>0)==(m>0) && closed==e.2,
            fifo::Probe::Read(k) if k>0 && (n==0 || m==0)=>n==m && closed==e.2,
            fifo::Probe::Read(k)=>{
                let actual=if n<k {n} else {k};let ideal=if m<k {m} else {k};
                d.body.subrange(d.cursor as int,(d.cursor+actual) as int)==body.take(ideal as int)
            },
        },
        _=>true,
    }
}
pub proof fn admitted_probe<O>(d:Kernel<O>,body:Seq<u8>,e:Entry<O>,q:fifo::Probe)
    requires d.result==e.1,payload_sample(d,body,e,q),
    ensures ({
        let pipe=fifo::Snapshot{closed:live(d)==Set::<nat>::empty(),..gate::sampled_pipe(d.state)};
        fifo::row(fifo::Step{metadata:(),result:d.result,pipe},d.cursor,d.body,q).1==response(e,body,Some(q))
    })
{
    if let fifo::Return::Ordinary(limit)=d.result {
        if let fifo::Probe::Read(k)=fifo::effective(q,limit) {
            let n=(d.body.len()-d.cursor) as nat;
            let actual=if k<n {k} else {n};
            let ideal=if k<body.len() {k} else {body.len()};
            let end=if d.cursor+k<d.body.len() {d.cursor+k} else {d.body.len()};
            assert(end==d.cursor+actual);
            assert(body.take(ideal as int) =~= body.subrange(0,ideal as int));
            if k==0 {assert(d.body.subrange(d.cursor as int,d.cursor as int) =~= seq![]);}
        }
    }
}

// These return classes do not inspect the pipe or advance its read cursor.
// None in the outer option means that the reply depends on the pipe.
pub open spec fn independent_reply(q:fifo::Probe,r:fifo::Return)->Option<Option<fifo::Reply>> {
    match r {
        fifo::Return::Pending=>Some(None),
        fifo::Return::Error(e) if e==11=>Some(Some(fifo::Reply::Again)),
        fifo::Return::Error(e)=>Some(Some(fifo::Reply::Error(e))),
        fifo::Return::Ordinary(n)=>match fifo::effective(q,n) {
            fifo::Probe::Read(k) if k==0=>Some(Some(fifo::Reply::Bytes(seq![]))),
            _=>None,
        },
    }
}

pub proof fn independent_probe(q:fifo::Probe,r:fifo::Return,s:fifo::Snapshot,pos:nat,body:Seq<u8>)
    requires independent_reply(q,r).is_some(),r is Ordinary ==> pos<=body.len(),
    ensures fifo::row(fifo::Step{metadata:(),result:r,pipe:s},pos,body,q).1==independent_reply(q,r).unwrap(),
        fifo::consumed(independent_reply(q,r).unwrap())==0,
{
    if r is Ordinary {
        assert(body.subrange(pos as int,pos as int) =~= seq![]);
    }
}

pub open spec fn independent_pair<O>(d:Kernel<O>,e:Entry<O>,q:fifo::Probe)->bool {
    &&& independent_reply(q,d.result).is_some()
    &&& independent_reply(q,d.result)==independent_reply(q,e.1)
    &&& d.result is Ordinary ==> d.cursor<=d.body.len()
}

// Stage and fd evidence is needed only on calls to the enrolled address.
// Other protected replies and the entire public round still have to match.
pub open spec fn certified<R,F,A,O,K,T>(z:Model<R,F,A,O,K,T>,d:Kernel<O>,u:Request,
    a:A,f:Private<R,F>,m:Memory<A,O>,k:K,t:T)->bool {
    let directive=(z.propose)(m,a,t);
    let x=protected_round(z,f,u,a,directive,k);
    let entry=(directive.entry)(x.release);
    &&& d.public==publish()(m,a,directive,x.release,t).1
    &&& d.surrounding==x.surrounding
    &&& match view::selected(z.owner,u) {None=>true,Some(q)=>{
        let w=d.state;let ops=d.changes;
        independent_pair(d,entry,q) || (entry.1==d.result && (payload_sample(d,x.pending,entry,q) || {
            &&& entry.2==(w.guard_retired || w.guard_dropped)
            &&& d.writer!=d.guard && d.initial.contains(d.writer) && !d.initial.contains(d.guard)
            &&& forall|i:int|0<=i<ops.len() ==> gate::preserves_ends(#[trigger] ops[i],d.writer,d.guard)
            &&& w.stage.closed==ops.contains(gate::PipeChange::CloseStage)
            &&& entry.2==ops.contains(gate::PipeChange::CloseGuard)
            &&& d.cursor==0 && (w.stage.write_time.is_none() || d.body.len()==0) && x.pending.len()==0
            &&& gate::closure_sensitive(q,d.result) && entry.2 ==> w.stage.closed &&
                live(d).remove(d.writer).remove(d.guard)==Set::<nat>::empty()
        }))
    }}
}

pub proof fn joint_round<R,F,S,A,O,K,T,C>(z:Model<R,F,A,O,K,T>,backend:Backend<S,A,O,C>,s:S,
    f:Private<R,F>,m:Memory<A,O>,h:j::History<Public<O>>,host:j::Host<Public<O>,A>,
    cmd:(Request,j::Bytes),coin:C,k:K,t:T)
    requires ({
        let a=host(j::host_history(h),cmd.1);
        certified(z,backend(s,cmd.0,a,coin).1,cmd.0,a,f,m,k,t)
    }),
    ensures ({
        let x=j::advance(deployed(z.owner,backend,z.render),host,s,h,cmd,coin);
        let y=j::advance(ideal(z),host,(f,m),h,cmd,(k,t));
        &&& x.1==y.1
        &&& j::host_history(h.push(x.1))==j::host_history(h.push(y.1))
    })
{
    let u=cmd.0;let a=host(j::host_history(h),cmd.1);
    let d=backend(s,u,a,coin).1;let directive=(z.propose)(m,a,t);
    let x=protected_round(z,f,u,a,directive,k);let e=(directive.entry)(x.release);
    if let Some(q)=view::selected(z.owner,u) {
        if independent_pair(d,e,q) {
            let pipe=fifo::Snapshot{closed:live(d)==Set::<nat>::empty(),..gate::sampled_pipe(d.state)};
            let ideal_pipe=fifo::Snapshot{owner:seq![],appended:x.pending.len()>0,closed:e.2};
            independent_probe(q,d.result,pipe,d.cursor,d.body);
            independent_probe(q,e.1,ideal_pipe,0,x.pending);
        } else if payload_sample(d,x.pending,e,q) {
            admitted_probe(d,x.pending,e,q);
        } else {
            gate::withheld_guard_row(d.state,d.body,q,d.result,(),d.initial,d.writer,d.guard,d.changes);
            if let fifo::Return::Ordinary(n)=d.result {
                if let fifo::Probe::Read(cap)=fifo::effective(q,n) {
                    if cap==0 {assert(x.pending.subrange(0,0) =~= seq![]);}
                }
            }
            assert(response(e,x.pending,Some(q))==gate::empty_reply(q,d.result,e.2));
        }
    }
}

pub open spec fn reached<R,F,S,A,O,K,T,C>(z:Model<R,F,A,O,K,T>,backend:Backend<S,A,O,C>,s:S,
    i:(Private<R,F>,Memory<A,O>),env:j::Env<Public<O>,Request>,host:j::Host<Public<O>,A>,
    h:j::History<Public<O>>,lc:Seq<C>,rc:Seq<(K,T)>)->bool decreases lc.len()
{
    match env(h) {None=>true,Some(cmd)=>{
        if lc.len()==0 || rc.len()==0 {lc.len()==rc.len()} else {
            let a=host(j::host_history(h),cmd.1);
            let x=j::advance(deployed(z.owner,backend,z.render),host,s,h,cmd,lc[0]);
            let y=j::advance(ideal(z),host,i,h,cmd,rc[0]);
            &&& certified(z,backend(s,cmd.0,a,lc[0]).1,cmd.0,a,i.0,i.1,rc[0].0,rc[0].1)
            &&& reached(z,backend,x.0,y.0,env,host,h.push(x.1),lc.skip(1),rc.skip(1))
        }
    }}
}

pub proof fn stopped_joint<R,F,S,A,O,K,T,C>(z:Model<R,F,A,O,K,T>,backend:Backend<S,A,O,C>,s:S,
    i:(Private<R,F>,Memory<A,O>),env:j::Env<Public<O>,Request>,host:j::Host<Public<O>,A>,
    h:j::History<Public<O>>,lc:Seq<C>,rc:Seq<(K,T)>)
    requires reached(z,backend,s,i,env,host,h,lc,rc),
    ensures ({
        let x=j::run(deployed(z.owner,backend,z.render),env,host,s,h,lc);
        let y=j::run(ideal(z),env,host,i,h,rc);
        &&& x==y && j::host_history(x)==j::host_history(y)
    }),
    decreases lc.len(),
{
    if let Some(cmd)=env(h) {
        if lc.len()>0 && rc.len()>0 {
            joint_round(z,backend,s,i.0,i.1,h,host,cmd,lc[0],rc[0].0,rc[0].1);
            let x=j::advance(deployed(z.owner,backend,z.render),host,s,h,cmd,lc[0]);
            let y=j::advance(ideal(z),host,i,h,cmd,rc[0]);
            stopped_joint(z,backend,x.0,y.0,env,host,h.push(x.1),lc.skip(1),rc.skip(1));
        }
    }
}

}

verus! {

pub struct RealDraw<S,C,E> {pub state:S,pub tape:Seq<C>,pub retained:E}
pub struct IdealDraw<R,F,K,E> {pub receiver:R,pub other:F,pub tape:Seq<K>,pub retained:E}
pub open spec fn start<R,F,K,E>(y:IdealDraw<R,F,K,E>)->Private<R,F> {
    Private{core:receipt::Ideal{core:app::IdealState{worker:app::empty(),frozen:None,closed:false},
        receiver:y.receiver,bit:None,seen:None},other:y.other,pending:seq![]}
}
pub type Seed<T>=spec_fn(nat)->T;
pub type Strategy<E,O>=spec_fn(E)->j::Env<Public<O>,Request>;
pub type Test<E,O>=spec_fn(E,j::History<Public<O>>)->bool;

pub open spec fn fresh<A,O>()->Memory<A,O> {
    Memory{past:seq![],bit:None,closed:false}
}
pub open spec fn draw_tape<K,T>(private:Seq<K>,seed:Seed<T>)->Seq<(K,T)> {
    private.map(|i:int,k:K|(k,seed(i as nat)))
}
pub open spec fn real_score<R,F,S,A,O,K,T,C,E>(z:Model<R,F,A,O,K,T>,backend:Backend<S,A,O,C>,
    x:RealDraw<S,C,E>,env:Strategy<E,O>,host:j::Host<Public<O>,A>,test:Test<E,O>)->real {
    if test(x.retained,j::run(deployed(z.owner,backend,z.render),env(x.retained),host,x.state,seq![],x.tape))
        {1real} else {0real}
}
pub open spec fn ideal_score<R,F,A,O,K,T,E>(z:Model<R,F,A,O,K,T>,y:IdealDraw<R,F,K,E>,
    seed:Seed<T>,env:Strategy<E,O>,host:j::Host<Public<O>,A>,test:Test<E,O>)->real {
    if test(y.retained,j::run(ideal(z),env(y.retained),host,(start(y),fresh()),seq![],draw_tape(y.tape,seed)))
        {1real} else {0real}
}
pub open spec fn witness<R,F,S,A,O,K,T,C,E>(z:Model<R,F,A,O,K,T>,backend:Backend<S,A,O,C>,
    x:RealDraw<S,C,E>,y:IdealDraw<R,F,K,E>,seed:Seed<T>,env:Strategy<E,O>,host:j::Host<Public<O>,A>)->bool {
    x.retained==y.retained && reached(z,backend,x.state,(start(y),fresh()),env(x.retained),host,
        seq![],x.tape,draw_tape(y.tape,seed))
}

// The single public proposer is fixed in z. Its full seed stream is sampled
// independently of the protected receiver, private randomness and environment
// state in the ideal marginal. The coupling is purely a proof witness.
pub proof fn joint_advantage<R,F,S,A,O,K,T,C,E>(z:Model<R,F,A,O,K,T>,backend:Backend<S,A,O,C>,
    nr:nat,nc:nat,nk:nat,m:nat,p:spec_fn(nat)->real,q:spec_fn(nat)->real,coins:spec_fn(nat)->real,
    w:spec_fn(nat)->real,l:spec_fn(nat)->nat,r:spec_fn(nat)->nat,
    left:spec_fn(nat)->RealDraw<S,C,E>,right:spec_fn(nat)->IdealDraw<R,F,K,E>,seed:spec_fn(nat)->Seed<T>,
    env:Strategy<E,O>,host:j::Host<Public<O>,A>,test:Test<E,O>)
    requires nk>0,crate::read_risk::sum(nr,p)==1real,crate::read_risk::sum(nc,q)==1real,crate::read_risk::sum(nk,coins)==1real,
        forall|i:nat|i<nc ==> #[trigger] q(i)>=0real, forall|i:nat|i<nk ==> #[trigger] coins(i)>=0real,
        forall|i:nat|i<nr ==> crate::read_risk::projected_mass(m,w,l,i)<=#[trigger] p(i),
        forall|i:nat|i<nc*nk ==> crate::read_risk::projected_mass(m,w,r,i)<=#[trigger] crate::withheld_guard_law::product(q,coins,nk)(i),
        forall|i:nat|i<m ==> #[trigger] w(i)>=0real && l(i)<nr && r(i)<nc*nk,
    ensures ({
        let x=|i:nat|real_score(z,backend,left(i),env,host,test);
        let y=|j:nat|ideal_score(z,right(j/nk),seed(j%nk),env,host,test);
        let matched=|i:nat|if witness(z,backend,left(l(i)),right(r(i)/nk),seed(r(i)%nk),env,host) {1real} else {0real};
        let limit=1real-crate::read_risk::avg(m,w,matched);
        let gap=crate::read_risk::avg(nr,p,x)-crate::read_risk::avg(nc*nk,crate::withheld_guard_law::product(q,coins,nk),y);
        -limit<=gap<=limit
    })
{
    let x=|i:nat|real_score(z,backend,left(i),env,host,test);
    let y=|j:nat|ideal_score(z,right(j/nk),seed(j%nk),env,host,test);
    let matched=|i:nat|if witness(z,backend,left(l(i)),right(r(i)/nk),seed(r(i)%nk),env,host) {1real} else {0real};
    let cost=|i:nat|1real-matched(i);
    assert forall|i:nat|i<m implies #[trigger] w(i)>=0real && l(i)<nr && r(i)<nc*nk &&
        -cost(i)<=x(l(i))-y(r(i))<=cost(i) by {
        let a=left(l(i));let b=right(r(i)/nk);let coin=seed(r(i)%nk);
        if witness(z,backend,a,b,coin,env,host) {
            stopped_joint(z,backend,a.state,(start(b),fresh()),env(a.retained),host,
                seq![],a.tape,draw_tape(b.tape,coin));
        }
    }
    crate::withheld_guard_law::product_total(nc,nk,q,coins);
    crate::read_risk::transport_bound(nr,nc*nk,m,p,crate::withheld_guard_law::product(q,coins,nk),w,l,r,x,y,cost);
    assert((|i:nat|1real-cost(i)) =~= matched);
}

}
