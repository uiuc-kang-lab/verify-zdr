//! Instantiate the bounded receipt-time epoch from the retained checkpoint.
use crate::{immutable_checkpoint_handoff as file, isolated_application as app,
    isolated_qwen, isolated_stream, joint as j, receipt_time_profile as receipt, sealed_reader};
use confined_inference::decoder::bf16_weights;
use vstd::prelude::*;

verus! {

// The hashing pass and child loader may use independent read partitions.
// The real evaluator takes exactly the child's read buffer. The ideal
// evaluator takes the enrolled model, fixed before either pass. All
// receipt releases, addressed reads and adaptive stops use the original game.
pub proof fn checked_epoch<M,R,A,O,T,D>(resident:Seq<u8>,selected:Seq<u8>,
    hash_reads:Seq<file::Reply>,load_reads:Seq<file::Reply>,load_mode:file::Mode,
    digest:spec_fn(Seq<u8>)->D,drive:receipt::Drive<M,A,T,O>,
    recv:receipt::Receiver<R,A,O,bool>,done:app::Finish<bool>,address:j::Address,
    machine:M,receiver:R,env:j::Env<receipt::View<O>,isolated_stream::Request>,
    host:j::Host<receipt::View<O>,A>,tape:Seq<(bool,T)>)
    requires file::faithful(resident,hash_reads,file::Mode::HashBySize),
        file::faithful(resident,load_reads,load_mode),
        file::pass(hash_reads,file::Mode::HashBySize,resident.len()).phase is Done,
        file::pass(load_reads,load_mode,resident.len()).phase is Done,
        digest(file::pass(hash_reads,file::Mode::HashBySize,resident.len()).bytes)==digest(selected),
    ensures ({
        let loaded=file::pass(load_reads,load_mode,resident.len()).bytes;
        let real_eval=isolated_qwen::evaluator(bf16_weights(loaded));
        let ideal_eval=isolated_qwen::evaluator(bf16_weights(selected));
        let decode=|bytes:Seq<u8>|sealed_reader::text(bytes);
        let state=receipt::Real{core:app::Real{machine,worker:app::empty(),latch:None,consumed:false},
                                receiver,seen:None};
        let real_world=receipt::sealed_recipient(receipt::real(drive,recv,real_eval,done,address),address,decode);
        let ideal=receipt::sealed_recipient(receipt::simulator(drive,recv,ideal_eval,done,address),address,decode);
        ||| j::run(real_world,env,host,(state,receipt::SealedReader::Waiting),Seq::empty(),tape)
            == j::run(ideal,env,host,(receipt::corresponding(state),receipt::SealedReader::Waiting),
                      Seq::empty(),tape)
        ||| resident!=selected && digest(resident)==digest(selected)
    })
{
    file::checked_decoder_image(resident,selected,hash_reads,load_reads,load_mode,digest);
    receipt::sealed_qwen_epoch(bf16_weights(selected),drive,recv,done,address,machine,receiver,env,host,tape);
}
}

verus! {

// Inspect the original adaptive path, including addressed reads, only to
// certify which evaluator calls need to agree. This predicate is proof data;
// it is never an input to the public simulator.
pub open spec fn admissions_agree<M,R,A,O,T>(
    left:app::Eval<bool>,right:app::Eval<bool>,drive:receipt::Drive<M,A,T,O>,
    recv:receipt::Receiver<R,A,O,bool>,done:app::Finish<bool>,addr:j::Address,
    env:j::Env<receipt::View<O>,isolated_stream::Request>,host:j::Host<receipt::View<O>,A>,
    s:(receipt::Real<M,R>,receipt::SealedReader),h:j::History<receipt::View<O>>,tape:Seq<(bool,T)>)
    ->bool decreases tape.len()
{
    if tape.len()==0 || env(h).is_none() {true} else {
        let cmd=env(h).unwrap();
        let action=host(j::host_history(h),cmd.1);
        let tick=tape[0];
        let user=cmd.0.0;
        let core=s.0.core;
        let op=drive(core.machine,core.latch,s.0.seen,action,tick.1).1.op;
        let admit=core.latch.is_none() && !core.consumed && !core.worker.active
                  && op==app::Op::Admit && user.len()<=64;
        let w=receipt::sealed_recipient(receipt::real(drive,recv,left,done,addr),addr,
                                      |b:Seq<u8>|sealed_reader::text(b));
        let (next,row)=j::advance(w,host,s,h,cmd,tick);
        (admit ==> left(user,tick.0)==right(user,tick.0)) &&
            admissions_agree(left,right,drive,recv,done,addr,env,host,next,h.push(row),tape.skip(1))
    }
}

pub proof fn reached_evaluations<M,R,A,O,T>(
    left:app::Eval<bool>,right:app::Eval<bool>,drive:receipt::Drive<M,A,T,O>,
    recv:receipt::Receiver<R,A,O,bool>,done:app::Finish<bool>,addr:j::Address,
    env:j::Env<receipt::View<O>,isolated_stream::Request>,host:j::Host<receipt::View<O>,A>,
    s:(receipt::Real<M,R>,receipt::SealedReader),h:j::History<receipt::View<O>>,tape:Seq<(bool,T)>)
    requires receipt::valid(s.0), admissions_agree(left,right,drive,recv,done,addr,env,host,s,h,tape),
    ensures ({
        let decode=|b:Seq<u8>|sealed_reader::text(b);
        let w=receipt::sealed_recipient(receipt::real(drive,recv,left,done,addr),addr,decode);
        let v=receipt::sealed_recipient(receipt::simulator(drive,recv,right,done,addr),addr,decode);
        j::run(w,env,host,s,h,tape)==j::run(v,env,host,(receipt::corresponding(s.0),s.1),h,tape)
    })
    decreases tape.len(),
{
    if tape.len()>0 && env(h).is_some() {
        let decode=|b:Seq<u8>|sealed_reader::text(b);
        let w=receipt::sealed_recipient(receipt::real(drive,recv,left,done,addr),addr,decode);
        let base=receipt::real(drive,recv,right,done,addr);
        let cmd=env(h).unwrap();
        let a=host(j::host_history(h),cmd.1);
        let c=tape[0];
        assert(receipt::real(drive,recv,left,done,addr)(s.0,cmd.0.0,a,c)==base(s.0,cmd.0.0,a,c));
        receipt::one_step(drive,recv,right,done,addr,s.0,cmd.0.0,a,c);
        let (next,row)=j::advance(w,host,s,h,cmd,c);
        reached_evaluations(left,right,drive,recv,done,addr,env,host,next,h.push(row),tape.skip(1));
    }
}
}

verus! {

// Average over original strategy, test and execution tapes. The right
// column changes only the evaluator and uses the same causal simulator.
// The loss is zero on every path stopped before a differing admission.
pub type Trial<M,R,O,A,T>=j::Trial<(receipt::Real<M,R>,receipt::SealedReader),(bool,T),
    receipt::View<O>,isolated_stream::Request,A>;

pub open spec fn right_trial<M,R,O,A,T>(trial:Trial<M,R,O,A,T>)
    -> j::Trial<((receipt::Ideal<R>,receipt::Sim<M>),receipt::SealedReader),
                (bool,T),receipt::View<O>,isolated_stream::Request,A>
{
    j::Trial {env:trial.env,host:trial.host,test:trial.test,
        state:(receipt::corresponding(trial.state.0),trial.state.1),tape:trial.tape}
}

pub proof fn admission_error_budget<M,R,A,O,T>(
    left:app::Eval<bool>,right:app::Eval<bool>,drive:receipt::Drive<M,A,T,O>,
    recv:receipt::Receiver<R,A,O,bool>,done:app::Finish<bool>,addr:j::Address,n:nat,
    weight:spec_fn(nat)->real,trial:spec_fn(nat)->Trial<M,R,O,A,T>)
    requires forall|i:nat| i<n ==> #[trigger] weight(i)>=0real && receipt::valid(trial(i).state.0),
    ensures ({
        let decode=|b:Seq<u8>|sealed_reader::text(b);
        let w=receipt::sealed_recipient(receipt::real(drive,recv,left,done,addr),addr,decode);
        let v=receipt::sealed_recipient(receipt::simulator(drive,recv,right,done,addr),addr,decode);
        let gap=crate::read_risk::avg(n,weight,|i:nat|j::bit(w,trial(i)) as real)
              - crate::read_risk::avg(n,weight,|i:nat|j::bit(v,right_trial(trial(i))) as real);
        let bad=crate::read_risk::avg(n,weight,|i:nat| {
            let t=trial(i);
            if admissions_agree(left,right,drive,recv,done,addr,t.env,t.host,t.state,Seq::empty(),t.tape)
                {0real} else {1real}
        });
        -bad<=gap<=bad
    })
{
    let decode=|b:Seq<u8>|sealed_reader::text(b);
    let w=receipt::sealed_recipient(receipt::real(drive,recv,left,done,addr),addr,decode);
    let v=receipt::sealed_recipient(receipt::simulator(drive,recv,right,done,addr),addr,decode);
    let x=|i:nat|j::bit(w,trial(i)) as real;
    let y=|i:nat|j::bit(v,right_trial(trial(i))) as real;
    let fee=|i:nat| {
        let t=trial(i);
        if admissions_agree(left,right,drive,recv,done,addr,t.env,t.host,t.state,Seq::empty(),t.tape)
            {0real} else {1real}
    };
    assert forall|i:nat| i<n implies #[trigger] weight(i)>=0real &&
        (weight(i)>0real ==> -fee(i)<=x(i)-y(i)<=fee(i)) by {
        let t=trial(i);
        if fee(i)==0real {
            assert(weight(i)>=0real);
            assert(receipt::valid(trial(i).state.0));
            reached_evaluations(left,right,drive,recv,done,addr,t.env,t.host,t.state,Seq::empty(),t.tape);
        }
    }
    receipt::residual_advantage(n,weight,x,y,fee);
}
}
