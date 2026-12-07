//! Single addressed V3 epoch on a trusted private executor and isolated public I/O.
use crate::joint as j;
use vstd::prelude::*;

verus! {
pub enum Op { Idle, Admit, Receipt, Cut, Receive, Retire }
pub struct Action<O> { pub op: Op, pub observation: O }
pub type View<O> = (O, Option<bool>, Option<bool>);
// The public driver models the complete public machine, including clock,
// queues, encrypted-channel metadata, failures, and intermediate I/O cuts.
pub type Driver<M,A,T,O> = spec_fn(M,Option<bool>,A,T)->(M,Action<O>);
pub type Eval<K> = spec_fn(Seq<u8>,K)->Seq<u8>;
pub struct Secret {
    pub active: bool, pub record: Option<Seq<u8>>, pub ready: bool, pub receipt: bool,
}
// The ideal mailbox contains only a record that may be delivered.
pub struct IdealState { pub worker: Secret, pub frozen: Option<Seq<u8>>, pub closed: bool }
pub struct Real<M> {
    pub machine: M, pub worker: Secret, pub latch: Option<bool>, pub consumed: bool,
}

pub open spec fn empty()->Secret {
    Secret{active:false,record:None,ready:false,receipt:false}
}
pub open spec fn work<K>(s:Secret,op:Op,input:Seq<u8>,progress:(bool,bool),k:K,eval:Eval<K>)->Secret {
    let w=match op {
        Op::Admit if !s.active && input.len()<=64 => Secret{active:true,record:Some(eval(input,k)),..empty()},
        Op::Receipt if s.active && progress.1 => Secret{receipt:true,..s},
        _=>s,
    };
    Secret{ready:w.active && (w.ready || progress.0),..w}
}
pub open spec fn delivered(addr:j::Address,r:Option<Seq<u8>>)->Seq<j::PrivateReply> {
    match r {
        Some(bytes)=>seq![j::PrivateReply{address:addr,reply:j::Reply::Record(bytes)}],
        None=>seq![],
    }
}
// K is a private execution seed. Completion can depend arbitrarily on the
// bounded input/private state. It cannot drive the public clock or I/O.
pub type Finish<K> = spec_fn(Secret,Seq<u8>,Op,K)->(bool,bool);
pub open spec fn real<M,A,T,K,O>(drive:Driver<M,A,T,O>,eval:Eval<K>,done:Finish<K>,addr:j::Address)
    ->j::World<Real<M>,(K,T),View<O>,Seq<u8>,A> {
    |s:Real<M>,u:Seq<u8>,a:A,c:(K,T)| {
        let (m,e)=drive(s.machine,s.latch,a,c.1);
        let w=if s.latch.is_none() && !s.consumed {
            work(s.worker,e.op,u,done(s.worker,u,e.op,c.0),c.0,eval)
        } else {s.worker};
        let cut=e.op==Op::Cut && s.latch.is_none() && !s.consumed;
        let bit=if cut {Some(w.receipt && w.ready && w.record.is_some())} else {None};
        let latch=if cut {bit} else {s.latch};
        let take=e.op==Op::Receive && latch.is_some() && !s.consumed;
        let retire=e.op==Op::Retire;
        let close=s.consumed || e.op==Op::Receive || retire;
        (Real{machine:m,worker:if close {empty()} else {w},latch,consumed:close},
         (e.observation,bit,if take {latch} else {None}),
         delivered(addr,if take && latch==Some(true) {w.record} else {None}))
    }
}

pub open spec fn functionality<K,A,O>(eval:Eval<K>,done:Finish<K>,addr:j::Address)
    ->j::Functionality<IdealState,Seq<u8>,A,Action<O>,K,Option<bool>> {
    |s:IdealState,u:Seq<u8>,_a:A,e:Action<O>,k:K| {
        let w=if s.closed {s.worker} else {work(s.worker,e.op,u,done(s.worker,u,e.op,k),k,eval)};
        let cut=!s.closed && e.op==Op::Cut;
        let frozen=if cut && w.ready && w.receipt {w.record} else {s.frozen};
        let take=e.op==Op::Receive;
        let clear=take || e.op==Op::Retire;
        (IdealState{worker:if clear {empty()} else {w},
            frozen:if clear {None} else {frozen},closed:s.closed || cut || clear},
         if cut {Some(frozen.is_some())} else {None},
         delivered(addr,if take {s.frozen} else {None}))
    }
}

pub struct Sim<M> {pub machine:M,pub bit:Option<bool>,pub closed:bool}
pub open spec fn simulator<M,A,T,K,O>(drive:Driver<M,A,T,O>,eval:Eval<K>,done:Finish<K>,addr:j::Address)
    ->j::World<(IdealState,Sim<M>),(K,T),View<O>,Seq<u8>,A> {
    j::ideal(
        |s:Sim<M>,a:A,t:T| drive(s.machine,s.bit,a,t).1,
        functionality(eval,done,addr),
        |s:Sim<M>,a:A,e:Action<O>,release:Option<bool>,t:T| {
            let bit=if release.is_some() {release} else {s.bit};
            let take=e.op==Op::Receive && bit.is_some() && !s.closed;
            (Sim{machine:drive(s.machine,s.bit,a,t).0,bit,closed:s.closed || e.op==Op::Receive || e.op==Op::Retire},
             (e.observation,release,if take {bit} else {None}))
        })
}

pub open spec fn corresponding<M>(s:Real<M>)->(IdealState,Sim<M>) {
    (IdealState{worker:s.worker,closed:s.consumed || s.latch.is_some(),
        frozen:if !s.consumed && s.latch==Some(true) {s.worker.record} else {None}},
     Sim{machine:s.machine,bit:s.latch,closed:s.consumed})
}

pub proof fn corresponding_step<M,A,T,K,O>(drive:Driver<M,A,T,O>,eval:Eval<K>,done:Finish<K>,
    addr:j::Address,s:Real<M>,u:Seq<u8>,a:A,c:(K,T))
    requires s.latch==Some(true) && !s.consumed ==> s.worker.record.is_some(),
        s.consumed ==> s.worker==empty(),
    ensures ({
        let x=real(drive,eval,done,addr)(s,u,a,c);
        let y=simulator(drive,eval,done,addr)(corresponding(s),u,a,c);
        &&& y.0==corresponding(x.0) && x.1==y.1 && x.2==y.2
        &&& x.0.latch==Some(true) && !x.0.consumed ==> x.0.worker.record.is_some()
        &&& x.0.consumed ==> x.0.worker==empty()
    }),
{}

pub proof fn application<M,A,T,K,O>(drive:Driver<M,A,T,O>,eval:Eval<K>,done:Finish<K>,addr:j::Address,
    s:Real<M>,env:j::Env<View<O>,Seq<u8>>,host:j::Host<View<O>,A>,h:j::History<View<O>>,tape:Seq<(K,T)>)
    requires s.latch==Some(true) && !s.consumed ==> s.worker.record.is_some(),
        s.consumed ==> s.worker==empty(),
    ensures j::run(real(drive,eval,done,addr),env,host,s,h,tape)
        ==j::run(simulator(drive,eval,done,addr),env,host,corresponding(s),h,tape),
    decreases tape.len(),
{
    if tape.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let a=host(j::host_history(h),cmd.1);
        let x=real(drive,eval,done,addr)(s,cmd.0,a,tape[0]);
        corresponding_step(drive,eval,done,addr,s,cmd.0,a,tape[0]);
        let row=j::advance(real(drive,eval,done,addr),host,s,h,cmd,tape[0]).1;
        application(drive,eval,done,addr,x.0,env,host,h.push(row),tape.skip(1));
    }
}
// A complete responsive epoch, and its missing-receipt and late-work
// counterparts. A repeated receive never returns a second answer.
pub proof fn epoch<K>(input:Seq<u8>,addr:j::Address,eval:Eval<K>,k:K,ready:bool,receipt:bool)
    requires input.len()<=64,
    ensures ({
        let drive=|m:nat,_bit:Option<bool>,a:Op,t:nat| (m+1,Action{op:a,observation:t});
        let progress=|_s:Secret,_u:Seq<u8>,_op:Op,_k:K| (ready,receipt);
        let w=real(drive,eval,progress,addr);
        let start=Real{machine:0nat,worker:empty(),latch:None,consumed:false};
        let admit=w(start,input,Op::Admit,(k,1nat));
        let ack=w(admit.0,seq![],Op::Receipt,(k,2nat));
        let cut=w(ack.0,seq![],Op::Cut,(k,3nat));
        let take=w(cut.0,seq![],Op::Receive,(k,4nat));
        let retry=w(take.0,seq![],Op::Receive,(k,5nat));
        &&& admit.2.len()==0 && ack.2.len()==0 && cut.2.len()==0
        &&& cut.1==(3nat,Some(ready && receipt),None)
        &&& take.1==(4nat,None,Some(ready && receipt))
        &&& take.2==delivered(addr,if ready && receipt {Some(eval(input,k))} else {None})
        &&& retry.1==(5nat,None,None) && retry.2.len()==0
    }),
{}

}
