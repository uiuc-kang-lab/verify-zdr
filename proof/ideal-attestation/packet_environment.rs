// The checker imports both the joint experiment and a verified, executable
// query driver with extra ghost postconditions on its original bodies.
use joint_game::{shared_bit, Bytes, Env, Host, History, PrivateReply, Round, host_history};
use query_driver::{self as schedule, Action, Address, Call, Command, Driver, GamePort, Input, PublicQueue, Snapshot};
use vstd::prelude::*;
#[path="packet_environment_arguments.rs"]
pub mod arguments;
use arguments::{Data,Buffers,Value,Arguments,fields};

verus! {

pub struct Wire {
    pub call:Call,
    pub address:Address,
    pub body:Value,
}
pub open spec fn destination(call:Call) -> Address {
    let i=(call.context as u128 + 1) as u128;
    let j=(call.session as u128 + 1) as u128;
    match call.channel {
        Input::Start=>Address::Root,
        Input::Context|Input::Prologue=>Address::Context(i),
        Input::InitiatorFirst|Input::InitiatorFinish|Input::ResponderFlight=>Address::Session(i,j),
        _=>Address::Message(i,j,1),
    }
}
pub open spec fn wire(a:Action,body:Data) -> Option<Wire> {
    match a {Action::Forward(call)=>Some(Wire {call,address:destination(call),body:fields(call.channel,body)}), _=>None}
}
pub type PacketOracle<G,K> = spec_fn(G,Wire,K)->(G,Option<Bytes>);
pub open spec fn lift<G,K>(game:PacketOracle<G,K>)->shared_bit::Oracle<G,Option<Wire>,K,Option<Bytes>> {
    |g:G,q:Option<Wire>,k:K| match q {None=>(g,None),Some(packet)=>game(g,packet,k)}
}
pub type Plan<M,U,A,D,B> = spec_fn(M,U,A,D)->(B,Command,Data);
pub type Publish<B,M,P> = spec_fn(B,Action,Option<Bytes>)->(M,P,Seq<PrivateReply>);
pub open spec fn prepare<M,U,A,D,B>(plan:Plan<M,U,A,D,B>)
    -> shared_bit::Prepare<(M,Snapshot),U,A,D,(B,Snapshot,Action),Option<Wire>>
{
    |m:(M,Snapshot),u:U,a:A,d:D| {
        let (b,cmd,data)=plan(m.0,u,a,d);
        let (s,action)=m.1.eval(cmd);
        ((b,s,action),wire(action,data))
    }
}
pub open spec fn finish<B,M,P>(publish:Publish<B,M,P>)
    -> shared_bit::Finish<(B,Snapshot,Action),Option<Bytes>,(M,Snapshot),P>
{
    |b:(B,Snapshot,Action),o:Option<Bytes>| {
        let (m,visible,private)=publish(b.0,b.2,o);
        ((m,b.1),visible,private)
    }
}
pub type Answer = (Option<Wire>,Option<Bytes>);
pub open spec fn emitted(rows:Seq<Answer>)->Seq<Call>
    decreases rows.len(),
{
    if rows.len()==0 {Seq::empty()} else {
        let rest=emitted(rows.skip(1));
        match rows[0].0 {None=>rest,Some(packet)=>seq![packet.call]+rest}
    }
}
pub open spec fn genuine(rows:Seq<Answer>)->bool {
    forall|i:int| 0<=i<rows.len() ==> match #[trigger] rows[i].0 {
        None=>rows[i].1.is_none(),Some(p)=>p.address==destination(p.call)
    }
}

proof fn follow<M,U,A,D,B,G,K,P>(plan:Plan<M,U,A,D,B>,publish:Publish<B,M,P>,game:PacketOracle<G,K>,
    env:Env<P,U>,host:Host<P,A>,m:M,s:Snapshot,g:G,h:History<P>,tape:Seq<(D,K)>,q:Seq<Call>)
    -> (last:Snapshot)
    requires s.accounts(q),
    ensures ({
        let rows=shared_bit::queries(prepare(plan),finish(publish),lift(game),env,host,(m,s),g,h,tape);
        &&& last.epochs_limit()==s.epochs_limit() && last.attempts_limit()==s.attempts_limit()
        &&& last.accounts(q+emitted(rows)) && emitted(rows).len()<=rows.len()
        &&& genuine(rows)
    }),
    decreases tape.len(),
{
    if tape.len()==0 || env(h).is_none() {
        assert(q+Seq::empty() =~= q);
        s
    } else {
        let cmd=env(h).unwrap();
        let a=host(host_history(h),cmd.1);
        let (b,order,body)=plan(m,cmd.0,a,tape[0].0);
        let (next_s,action)=s.eval(order);
        let packet=wire(action,body);
        let (ng,answer)=lift(game)(g,packet,tape[0].1);
        let (nm,public,private)=publish(b,action,answer);
        let hist=h.push(Round {signal:cmd.1,public,private});
        let before=if let Action::Forward(call)=action {q.push(call)} else {q};
        s.next(order,q);
        let last=follow(plan,publish,game,env,host,nm,next_s,ng,hist,tape.skip(1),before);
        let rest=shared_bit::queries(prepare(plan),finish(publish),lift(game),env,host,(nm,next_s),ng,hist,tape.skip(1));
        let rows=shared_bit::queries(prepare(plan),finish(publish),lift(game),env,host,(m,s),g,h,tape);
        assert(rows==seq![(packet,answer)]+rest);
        assert(rows.skip(1) =~= rest);
        assert(q+emitted(rows) =~= before+emitted(rest));
        assert forall|i:int| 0<=i<rows.len() implies match #[trigger] rows[i].0 {
            None=>rows[i].1.is_none(),Some(p)=>p.address==destination(p.call)
        } by {if i>0 {assert(rows[i]==rest[i-1]);}}
        last
    }
}

// The environment sees each protected row before selecting its next command.
// Non-Ask rounds and refused calls consume rounds but no packet submissions.
// A forwarded, silent call still consumes its single-use channel slot.
pub proof fn adaptive_packet_caps<M,U,A,D,B,G,K,P>(plan:Plan<M,U,A,D,B>,publish:Publish<B,M,P>,
    game:PacketOracle<G,K>,env:Env<P,U>,host:Host<P,A>,m:M,g:G,e:usize,c:usize,tape:Seq<(D,K)>)
    ensures ({
        let s=Snapshot::empty(e,c);
        let rows=shared_bit::queries(prepare(plan),finish(publish),lift(game),env,host,(m,s),g,Seq::empty(),tape);
        let history=joint_game::run(shared_bit::driver(prepare(plan),finish(publish),lift(game)),env,host,
            ((m,s),g),Seq::empty(),tape);
        let q=emitted(rows);
        &&& schedule::unique_lanes(q) && genuine(rows) && q.len()<=rows.len() && rows.len()==history.len() && rows.len()<=tape.len()
        &&& forall|ch:Input| #[trigger] schedule::calls(q,ch)<=schedule::cap(ch,e as nat,c as nat)
            && schedule::calls(q,ch)<=rows.len()
        &&& forall|i:int| 0<=i<q.len() ==> #[trigger] schedule::fits(q[i],e as nat,c as nat)
        &&& schedule::traffic_count(q)<=4*schedule::client_cap(e as nat,c as nat)+3*e
        &&& q.len()<=1+4*schedule::client_cap(e as nat,c as nat)+5*e
    }),
{
    let s=Snapshot::empty(e,c);
    Snapshot::initial(e,c);
    let empty=Seq::empty();
    let last=follow(plan,publish,game,env,host,m,s,g,empty,tape,Seq::empty());
    let rows=shared_bit::queries(prepare(plan),finish(publish),lift(game),env,host,(m,s),g,empty,tape);
    let q=emitted(rows);
    assert(Seq::empty()+q =~= q);
    last.limits(q,rows.len());
    shared_bit::oracle_budget(prepare(plan),finish(publish),lift(game),env,host,(m,s),g,empty,tape);
}

pub open spec fn bytes(v:Option<Vec<u8>>)->Option<Bytes> {
    match v {None=>None,Some(b)=>Some(b@)}
}

pub trait PacketPort {
    type State;
    spec fn state(&self)->Self::State;
    spec fn invocations(&self)->Seq<Wire>;
    spec fn game()->PacketOracle<Self::State,u64>;
    fn invoke(&mut self,call:Call,address:Address,args:Arguments,coin:u64)->(result:Option<Vec<u8>>)
        requires address==destination(call),
        ensures final(self).invocations()==old(self).invocations().push(Wire{call,address,body:args.value()}),
            (final(self).state(),bytes(result))==Self::game()(old(self).state(),Wire{call,address,body:args.value()},coin);
}

pub fn start(e:usize,c:usize)->(pair:(Driver,PublicQueue))
    ensures pair.0.valid(),pair.0.snapshot()==Snapshot::empty(e,c),pair.1.calls@.len()==0,
        pair.0.snapshot().accounts(pair.1.calls@),
{
    let d=Driver::new(e,c);
    proof {Snapshot::initial(e,c);}
    (d,PublicQueue {calls:Vec::new()})
}

pub fn dispatch<P:PacketPort>(d:&mut Driver,queue:&mut PublicQueue,port:&mut P,cmd:Command,data:Buffers,coin:u64)
    -> (out:(Action,Option<Vec<u8>>))
    requires old(d).valid(),
    ensures final(d).valid(),
        old(d).snapshot().accounts(old(queue).calls@) ==> final(d).snapshot().accounts(final(queue).calls@),
        final(port).invocations()==match wire(out.0,data.data()) {
            Some(w)=>old(port).invocations().push(w), None=>old(port).invocations()
        },
        (final(d).snapshot(),out.0)==old(d).snapshot().eval(cmd),
        final(queue).calls@==if let Action::Forward(call)=out.0 {old(queue).calls@.push(call)} else {old(queue).calls@},
        (final(port).state(),bytes(out.1))==lift(P::game())(old(port).state(),wire(out.0,data.data()),coin),
{
    proof {if d.snapshot().accounts(queue.calls@) {d.snapshot().next(cmd,queue.calls@);}}
    let action=d.step(cmd);
    match action {
        Action::Forward(call)=>{
            queue.submit(call);
            let address=call.address();
            let answer=port.invoke(call,address,data.select(call.channel),coin);
            (action,answer)
        }
        _=>(action,None)
    }
}
// A caller supplying the command and arguments of its local strategy runs the
// exact shared-bit world step. Private and visible output are computed only
// from that strategy's retained state, the scheduler action and the reply.
pub fn planned_round<M,U,A,D,B,V,P:PacketPort>(
    d:&mut Driver,queue:&mut PublicQueue,port:&mut P,cmd:Command,data:Buffers,coin:u64,
    Ghost(plan):Ghost<Plan<M,U,A,D,B>>, Ghost(publish):Ghost<Publish<B,M,V>>,
    Ghost(m):Ghost<M>, Ghost(u):Ghost<U>, Ghost(a):Ghost<A>, Ghost(local_coin):Ghost<D>,
) -> (out:(Action,Option<Vec<u8>>))
    requires old(d).valid(),cmd==plan(m,u,a,local_coin).1,data.data()==plan(m,u,a,local_coin).2,
    ensures final(d).valid(),
        old(d).snapshot().accounts(old(queue).calls@) ==> final(d).snapshot().accounts(final(queue).calls@),
        ({
            let world=shared_bit::driver(prepare(plan),finish(publish),lift(P::game()));
            let actual=world(((m,old(d).snapshot()),old(port).state()),u,a,(local_coin,coin));
            let (local,visible,private)=publish(plan(m,u,a,local_coin).0,out.0,bytes(out.1));
            &&& actual==(((local,final(d).snapshot()),final(port).state()),visible,private)
            &&& final(queue).calls@==if let Action::Forward(call)=out.0 {old(queue).calls@.push(call)} else {old(queue).calls@}
            &&& final(port).invocations()==match wire(out.0,data.data()) {
                Some(w)=>old(port).invocations().push(w), None=>old(port).invocations()
            }
        }),
{
    dispatch(d,queue,port,cmd,data,coin)
}

}

#[path="packet_environment_witness.rs"]
pub mod witness;
