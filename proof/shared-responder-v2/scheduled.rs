//! Connect the interleaved driver to the executable, single-use packet scheduler.
use super::*;
use interleaved_game::{PacketDevice,Plan,PlanStep,Route};
use packet_environment::{self as pe,arguments::{Arguments,Buffers,Data},PacketPort,Wire};
use query_driver::{Action as Decision,Call,Command,Driver,PublicQueue,Snapshot};
use sealed::{Sealed,Seed,stream};

verus! {

// Only a forwarded packet invokes the sealed challenger. The caller supplies
// its real channel arguments. The checker stages the existing sealed device.
pub struct Packets<O:PacketPort> { inner:Sealed<O> }
impl<O:PacketPort> Packets<O> {
    pub fn new(inner:O,words:Vec<u64>)->(p:Self)
        ensures p.state()==(Seed{inner:inner.state(),words:words@}),p.calls()==inner.invocations().len(),
    { Self { inner:Sealed::new(inner,words) } }
}
impl<O:PacketPort> PacketDevice for Packets<O> {
    type State=Seed<O::State>;
    type Command=(Call,Arguments);
    type Result=Option<Vec<u8>>;
    type Query=Wire;
    type Answer=Option<Bytes>;
    open spec fn query(command:Self::Command)->Wire {
        Wire{call:command.0,address:pe::destination(command.0),body:command.1.value()}
    }
    open spec fn answer(result:Option<Vec<u8>>)->Option<Bytes> { pe::bytes(result) }
    closed spec fn state(&self)->Self::State { self.inner.state() }
    closed spec fn calls(&self)->nat { self.inner.invocations().len() }
    open spec fn transition(s:Self::State,q:Wire)->(Self::State,Option<Bytes>) {
        stream(O::game())(s,q,0)
    }
    fn dispatch(&mut self,command:Self::Command)->(out:Option<Vec<u8>>) {
        self.inner.invoke(command.0,command.0.address(),command.1,0)
    }
}

pub enum Output<V> { Handshake(V), Application(Decision,Option<Vec<u8>>) }
pub type Request<P> = Move<P,(Command,Buffers)>;
pub open spec fn selected<P:PublicPort>(snap:Snapshot,cmd:Request<P>) -> (Snapshot,Route<H<P>,Wire,()>,Option<Decision>) {
    match cmd {
        Action::Handshake(h)=>(snap,Route::Responder(h),None),
        Action::Application((a,data))=>{
            let (next,decision)=snap.eval(a);
            (next,match pe::wire(decision,data.data()) {Some(w)=>Route::Packet(w),None=>Route::Local(())},Some(decision))
        },
    }
}

pub fn dispatch<P:PublicPort,O:PacketPort>(p:&mut P,g:&mut Packets<O>,
    d:&mut Driver,queue:&mut PublicQueue,cmd:Request<P>)->(out:Output<V<P>>)
    requires old(d).valid(),
    ensures final(d).valid(), ({
        let (snap,op,decision)=selected::<P>(old(d).snapshot(),cmd);
        let (np,ng,reply,i,j)=interleaved_game::routed::<P,Packets<O>,()>(old(p).state(),old(g).state(),op);
        &&& final(p).state()==np && final(g).state()==ng
        &&& final(d).snapshot()==snap && final(p).calls()==old(p).calls()+i && final(g).calls()==old(g).calls()+j
        &&& final(queue).calls@==match op {Route::Packet(w)=>old(queue).calls@.push(w.call),_=>old(queue).calls@}
        &&& old(d).snapshot().accounts(old(queue).calls@) ==> snap.accounts(final(queue).calls@)
        &&& match (out,reply) {
            (Output::Handshake(v),Route::Responder(o))=>v==o && decision.is_none(),
            (Output::Application(a,v),Route::Packet(o))=>decision==Some(a) && pe::bytes(v)==o,
            (Output::Application(a,v),Route::Local(()))=>decision==Some(a) && v.is_none(),
            _=>false,
        }
    })
{
    match cmd {
        Action::Handshake(h)=>Output::Handshake(forward::activate(p,h)),
        Action::Application((cmd,data))=>{
            let (a,v)=pe::dispatch(d,queue,&mut g.inner,cmd,data,0);
            Output::Application(a,v)
        },
    }
}

pub type Build<M,U,A,D,B> = spec_fn(M,U,A,D)->(B,Command,Data);
pub type Publish<M,B,V> = spec_fn(B,Decision,Option<Bytes>)->(M,V,Seq<PrivateReply>);
pub type Slot<B> = (Snapshot,B,Decision);

pub open spec fn plan<P:PublicPort,O:PacketPort,M,U,A,D,B>(build:Build<M,U,A,D,B>,publish:Publish<M,B,V<P>>)
    -> PlanStep<P,Packets<O>,(M,Snapshot),U,A,D,Slot<B>> {
    |s:(M,Snapshot),u:U,a:A,d:D| {
        let (b,cmd,data)=build(s.0,u,a,d);
        let (next,decision)=s.1.eval(cmd);
        match pe::wire(decision,data) {
            Some(q)=>Plan::Query((next,b,decision),q),
            None=>{
                let (m,v,private)=publish(b,decision,None);
                Plan::Local(((m,next),v,private))
            },
        }
    }
}
pub open spec fn finish<P:PublicPort,M,B>(publish:Publish<M,B,V<P>>)
    -> shared_bit::Finish<Slot<B>,Option<Bytes>,(M,Snapshot),V<P>> {
    |s:Slot<B>,reply:Option<Bytes>| {
        let (m,v,private)=publish(s.1,s.2,reply);
        ((m,s.0),v,private)
    }
}
pub open spec fn learn<P:PublicPort,M>(observer:Observe<P,M>)->Observe<P,(M,Snapshot)> {
    |s:(M,Snapshot),h:H<P>,v:V<P>| (observer(s.0,h,v),s.1)
}
}

verus! {

pub type Full<P,O,M> = State<P,interleaved_game::GameLocal<Packets<O>,(M,Snapshot)>>;
pub open spec fn wires<P:PublicPort,O:PacketPort,M,U,A,D,B>(notify:Notify<P>,observe:Observe<P,M>,
    build:Build<M,U,A,D,B>,publish:Publish<M,B,V<P>>,env:Env<V<P>,U>,host:Host<V<P>,Move<P,A>>,
    s:Full<P,O,M>,h:History<V<P>>,tape:Seq<D>)->Seq<Wire>
    decreases tape.len(),
{
    if tape.len()==0 { Seq::empty() } else {
        match env(h) {
            None=>Seq::empty(),
            Some(cmd)=>{
                let a=host(host_history(h),cmd.1);
                let emit=match a {
                    Action::Handshake(_)=>Seq::empty(),
                    Action::Application(action)=>{
                        let (_,c,data)=build(s.1.0.0,cmd.0,action,tape[0]);
                        match pe::wire(s.1.0.1.eval(c).1,data) { Some(w)=>seq![w], None=>Seq::empty() }
                    },
                };
                let world=interleaved_game::game::<P,Packets<O>,(M,Snapshot),U,A,D,Slot<B>>(notify,
                    learn::<P,M>(observe),plan::<P,O,M,U,A,D,B>(build,publish),finish::<P,M,B>(publish));
                let (next,row)=advance(world,host,s,h,cmd,tape[0]);
                emit+wires::<P,O,M,U,A,D,B>(notify,observe,build,publish,env,host,next,h.push(row),tape.skip(1))
            },
        }
    }
}

pub open spec fn retained(available:nat,used:nat)->int { if used>=available {0} else {available-used} }

pub open spec fn calls_of(ws:Seq<Wire>)->Seq<Call>{ ws.map(|_:int,w:Wire| w.call) }

// A handshake changes neither the single-use schedule snapshot nor the
// sealed packet tape. Forwarding consumes exactly its last available word.
// A local scheduling decision can update the snapshot without invoking G.
pub proof fn resources<P:PublicPort,O:PacketPort,M,U,A,D,B>(notify:Notify<P>,observe:Observe<P,M>,
    build:Build<M,U,A,D,B>,publish:Publish<M,B,V<P>>,env:Env<V<P>,U>,host:Host<V<P>,Move<P,A>>,
    s:Full<P,O,M>,h:History<V<P>>,tape:Seq<D>,past:Seq<Call>)
    requires s.1.0.1.accounts(past),
    ensures ({
        let ws=wires::<P,O,M,U,A,D,B>(notify,observe,build,publish,env,host,s,h,tape);
        let q=past+calls_of(ws);
        let (end,history,kinds)=interleaved_game::walk::<P,Packets<O>,(M,Snapshot),U,A,D,Slot<B>>(
            notify,learn::<P,M>(observe),plan::<P,O,M,U,A,D,B>(build,publish),finish::<P,M,B>(publish),env,host,s,h,tape);
        let before=s.1.0.1;
        &&& end.1.0.1.accounts(q) && end.1.0.1.epochs_limit()==before.epochs_limit()
            && end.1.0.1.attempts_limit()==before.attempts_limit()
        &&& ws.len()==interleaved_game::count(interleaved_game::Kind::Packet,kinds)
        &&& end.1.1.words==s.1.1.words.take(retained(s.1.1.words.len(),ws.len()))
        &&& forall|i:int| 0<=i<ws.len() ==> (#[trigger] ws[i]).address==pe::destination(ws[i].call)
        &&& query_driver::unique_lanes(q)
        &&& forall|ch:query_driver::Input| #[trigger] query_driver::calls(q,ch)
            <=query_driver::cap(ch,before.epochs_limit(),before.attempts_limit())
    }),
    decreases tape.len(),
{
    let obs=learn::<P,M>(observe);
    let planner=plan::<P,O,M,U,A,D,B>(build,publish);
    let fin=finish::<P,M,B>(publish);
    let world=interleaved_game::game::<P,Packets<O>,(M,Snapshot),U,A,D,Slot<B>>(notify,obs,planner,fin);
    let ws=wires::<P,O,M,U,A,D,B>(notify,observe,build,publish,env,host,s,h,tape);
    if tape.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let a=host(host_history(h),cmd.1);
        let (next,row)=advance(world,host,s,h,cmd,tape[0]);
        let tail=wires::<P,O,M,U,A,D,B>(notify,observe,build,publish,env,host,next,h.push(row),tape.skip(1));
        let (_,_,ks)=interleaved_game::walk::<P,Packets<O>,(M,Snapshot),U,A,D,Slot<B>>(
            notify,obs,planner,fin,env,host,next,h.push(row),tape.skip(1));
        let emit=match a {
            Action::Handshake(_)=>None,
            Action::Application(action)=>{
                let (_,c,data)=build(s.1.0.0,cmd.0,action,tape[0]);
                s.1.0.1.next(c,past);
                pe::wire(s.1.0.1.eval(c).1,data)
            },
        };
        let q=match emit {Some(w)=>past.push(w.call),None=>past};
        resources::<P,O,M,U,A,D,B>(notify,observe,build,publish,env,host,next,h.push(row),tape.skip(1),q);
        if let Some(w)=emit {
            assert(ws =~= seq![w]+tail);
            assert(calls_of(ws) =~= seq![w.call]+calls_of(tail));
            assert(past+calls_of(ws) =~= q+calls_of(tail));
            assert((seq![interleaved_game::Kind::Packet]+ks).skip(1) =~= ks);
            let original=s.1.1.words;
            let n=retained(original.len(),ws.len());
            assert(next.1.1.words==if original.len()>0 {original.drop_last()} else {original});
            assert(n==retained(next.1.1.words.len(),tail.len()));
            assert(next.1.1.words.take(n) =~= s.1.1.words.take(n));
            assert forall|i:int| 0<=i<ws.len() implies (#[trigger] ws[i]).address==pe::destination(ws[i].call) by {
                if i>0 { assert(ws[i]==tail[i-1]); }
            }
        } else {
            assert(ws =~= tail);
            assert((seq![interleaved_game::Kind::Local]+ks).skip(1) =~= ks);
            assert((seq![interleaved_game::Kind::Responder]+ks).skip(1) =~= ks);
        }
    } else {
        assert(ws =~= Seq::<Wire>::empty());
        assert(past+calls_of(ws) =~= past);
        assert(s.1.1.words.take(s.1.1.words.len() as int) =~= s.1.1.words);
        s.1.0.1.limits(past,past.len());
    }
    let (end,_,ks)=interleaved_game::walk::<P,Packets<O>,(M,Snapshot),U,A,D,Slot<B>>(notify,obs,planner,fin,env,host,s,h,tape);
    let result=past+calls_of(ws);
    assert(end.1.0.1.accounts(result));
    assert(end.1.0.1.epochs_limit()==s.1.0.1.epochs_limit() && end.1.0.1.attempts_limit()==s.1.0.1.attempts_limit());
    assert(ws.len()==interleaved_game::count(interleaved_game::Kind::Packet,ks));
    assert(end.1.1.words==s.1.1.words.take(retained(s.1.1.words.len(),ws.len())));
    assert forall|i:int| 0<=i<ws.len() implies (#[trigger] ws[i]).address==pe::destination(ws[i].call) by {}
    end.1.0.1.limits(result,result.len());

}
}
