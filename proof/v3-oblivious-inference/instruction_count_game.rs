//! Reduced isolated-epoch view: cumulative retired user instructions, readiness and
//! its qualified receipt stamp in instruction units. The recipient keeps the protected decoded byte stream.
use crate::{isolated_application as app, isolated_qwen as qwen, isolated_stream as stream,
    worker_instruction_count as worker, generate_instruction_count as generate, joint as j, postcut_decode as frame, receipt_time_profile as receipt,
    sidecar_instruction_count as gate, native_stage_count as stage, aead_instruction_count as crypto, fixed_read_count as reads};
#[path="authenticated_entry.rs"]
pub mod entry;
#[path="genuine_window.rs"]
pub mod genuine;
#[path="recipient_callback_count.rs"]
pub mod callback;
#[path="preloaded_read_count.rs"]
pub mod preload;
use confined_boundary::finite_oracle as prob;
use vstd::prelude::*;

verus! {

// A window in a single invocation of the audited direct-frame writer. The
// endpoints count retired instructions from entry, clamped to this execution.
// Equal endpoints represent rounds wholly outside the writer.
pub struct Window {pub returns:Seq<int>,pub begin:nat,pub end:nat}
pub open spec fn writer_count(bytes:Seq<u8>,window:Window)->nat {
    let n=frame::frame_writer(bytes,window.returns).insns;
    let begin=if window.begin<n {window.begin} else {n};
    let end=if window.end<n {window.end} else {n};
    (end-begin) as nat
}
pub open spec fn public_writer(w:Window)->nat {writer_count(Seq::new(17,|_:int|0u8),w)}
// Each client invokes canonical_record::prepare once per prepared record.
// The kth libc body is charged using its public operation, dispatch state,
// buffer placement and size. The count includes the call instruction in
// TOKENIZER_NONLIBC and the return instruction in the callee.
pub const TOKENIZER_NONLIBC:u64=12_430_470_217;
pub const TOKENIZER_LIBC_CALLS:u64=800;
pub type LibcCosts=spec_fn(nat)->nat;
pub open spec fn tokenizer_libc(cost:LibcCosts,n:nat)->nat decreases n {
    if n==0 {0} else {tokenizer_libc(cost,(n-1) as nat)+cost((n-1) as nat)}
}
pub open spec fn tokenizer_total(cost:LibcCosts)->nat {
    TOKENIZER_NONLIBC as nat+tokenizer_libc(cost,TOKENIZER_LIBC_CALLS as nat)
}
// With a witnessed acquisition the coordinate starts at read_preloaded
// entry. It includes canonical preparation only if that later call occurs.
// Intervening role-specific cue, close and caller instructions are separate.
pub struct TokenizerWindow {pub input:Option<preload::Preparation>,pub libc:LibcCosts,pub begin:nat,pub end:nat}
pub open spec fn tokenizer_supported(w:TokenizerWindow)->bool {
    match w.input {None=>true,Some(p)=>preload::supported(p)}
}
pub open spec fn acquired_span(w:TokenizerWindow)->nat {
    match w.input {None=>tokenizer_total(w.libc),
        Some(p)=>preload::count(p.read)+if p.enters_prepare {tokenizer_total(w.libc)} else {0}}
}
pub open spec fn tokenizer_prefix(cost:LibcCosts,x:nat)->nat {
    let full=tokenizer_total(cost);
    if x<full {x} else {full}
}
pub open spec fn tokenizer_count(w:TokenizerWindow)->nat {
    if w.input.is_none() {(tokenizer_prefix(w.libc,w.end)-tokenizer_prefix(w.libc,w.begin)) as nat}
    else {
        let total=acquired_span(w);
        let a=if w.begin<total {w.begin} else {total};
        let b=if w.end<total {w.end} else {total};
        (b-a) as nat
    }
}
pub proof fn tokenizer_ledger(cost:LibcCosts,a:nat,b:nat,c:nat)
    requires a<=b<=c,
    ensures tokenizer_count(TokenizerWindow{input:None,libc:cost,begin:a,end:b})+tokenizer_count(TokenizerWindow{input:None,libc:cost,begin:b,end:c})
                ==tokenizer_count(TokenizerWindow{input:None,libc:cost,begin:a,end:c}),
            a==0 && c>=tokenizer_total(cost) ==> tokenizer_count(TokenizerWindow{input:None,libc:cost,begin:a,end:c})
                ==12_430_470_217+tokenizer_libc(cost,800),
{}
pub proof fn acquisition_cut(cost:LibcCosts,p:preload::Preparation)
    requires preload::supported(p),
    ensures ({
        let n=preload::count(p.read);
        let w=TokenizerWindow{input:Some(p),libc:cost,begin:0,end:n};
        &&& tokenizer_count(w)==n
        &&& tokenizer_count(TokenizerWindow{begin:n,end:acquired_span(w),..w})
            ==if p.enters_prepare {tokenizer_total(cost)} else {0}
        &&& !preload::acquired(p.read) ==> acquired_span(w)==n
    }),
{}
pub struct GateWindow {pub classes:Seq<gate::ReturnClass>,pub begin:nat,pub end:nat}
pub struct Charge {pub entry:nat,pub genuine:nat,pub callback:nat,pub fixed_reads:nat,pub aead:nat,pub window:Window,pub tokenizer:TokenizerWindow,pub service:generate::Window,pub worker:worker::Window,pub step:generate::StepOffsets,pub gate:GateWindow,pub native_stage:nat,pub other:nat}
pub struct Native {pub frame:[u8;17],pub charge:Charge}
pub open spec fn gate_cost(profile:gate::Profile,w:GateWindow)->nat {
    gate::class_window(profile,w.classes,w.begin,w.end)
}
pub open spec fn charge(profile:gate::Profile,bytes:Seq<u8>,c:Charge)->nat {
    c.entry+c.genuine+c.callback+c.fixed_reads+c.aead+c.native_stage+c.other+worker::count(c.worker)+writer_count(bytes,c.window)+generate::count(c.service)+generate::steps(c.service,c.step)+gate_cost(profile,c.gate)+tokenizer_count(c.tokenizer)
}
pub open spec fn public_cost(profile:gate::Profile,c:Charge)->nat {charge(profile,Seq::new(17,|i:int|0u8),c)}

pub proof fn same_writer_count(profile:gate::Profile,bytes:[u8;17],c:Charge)
    ensures charge(profile,bytes@,c)==public_cost(profile,c),
{
    let blank=Seq::new(17,|i:int|0u8);
    frame::direct_frame_schedule(bytes@,blank,c.window.returns,0);
}

// At a physical cut the decoder's raw returns and the two 17-byte
// buffers are private. Its return classes are relative to remaining bytes.
// Service windows track the normal generate caller and the audited
// step, its callees, and the five direct resets. All remaining work needs its own accounting.
pub struct KernelCut {
    pub entry:Option<entry::Window>,pub genuine:Option<genuine::Window>,pub callback:Option<callback::Window>,pub fixed_reads:Option<reads::Window>,
    pub service_aead:Seq<crypto::Window>,pub client_aead:Seq<crypto::Window>,
    pub writer_frame:[u8;17],pub writer:Window,pub tokenizer:TokenizerWindow,pub service:generate::Window,pub worker:worker::Window,pub step:generate::StepOffsets,
    pub decoder_frame:[u8;17],pub decoder:gate::Window,pub native_stage:Option<stage::Window>,pub other:nat,
}
pub open spec fn aead(c:KernelCut)->nat {
    crypto::windows(crypto::Machine::Service,c.service_aead)+crypto::windows(crypto::Machine::Client,c.client_aead)
}
pub open spec fn normalize(c:KernelCut)->Native {
    let d=c.decoder;
    Native{frame:c.writer_frame,charge:Charge{entry:entry::cost(c.entry),genuine:genuine::cost(c.genuine),callback:callback::cost(c.callback),fixed_reads:reads::cost(c.fixed_reads),aead:aead(c),window:c.writer,tokenizer:c.tokenizer,service:c.service,worker:c.worker,step:c.step,native_stage:stage::scheduled(c.native_stage),other:c.other,
        gate:GateWindow{classes:gate::classes(c.decoder_frame@,d.replies),begin:d.begin,end:d.end}}}
}
pub proof fn native_charge(profile:gate::Profile,c:KernelCut)
    requires generate::step_window(c.service,c.step), stage::supported(c.native_stage),
    ensures ({
        let n=normalize(c);
        let rest=entry::cost(c.entry)+genuine::cost(c.genuine)+callback::cost(c.callback)+reads::cost(c.fixed_reads)+aead(c)+stage::raw(c.native_stage)+tokenizer_count(c.tokenizer)+c.other+worker::count(c.worker)+writer_count(c.writer_frame@,c.writer)+gate::raw_window(profile,c.decoder_frame@,c.decoder);
        &&& charge(profile,n.frame@,n.charge)==rest+generate::count(c.service)+generate::steps(c.service,c.step)
        &&& c.service==generate::whole() ==> charge(profile,n.frame@,n.charge)==rest+2_015_148_178_841
    })
{
    stage::normalize(c.native_stage);
    gate::normalize_window(profile,c.decoder_frame@,c.decoder);
    generate::nested_counts(c.service,c.step,c.service.begin,c.step.begin);
}

pub type Plan<M,A,T>=receipt::Drive<M,A,T,Charge>;
pub type Machine<M>=(M,nat);
pub type State<M,R>=(receipt::Real<Machine<M>,R>,receipt::SealedReader);
pub type Public=receipt::View<nat>;
pub type Request=stream::Request;
pub type Census<M,R,A,T>=spec_fn(State<M,R>,Request,A,(bool,T),Charge)->Native;
pub type Arrival<R,A>=spec_fn(R,Seq<u8>,A,app::Action<nat>,Option<bool>,bool)->(R,Option<bool>);

pub open spec fn receiver<R,A>(arrival:Arrival<R,A>)->receipt::Receiver<R,A,nat,bool> {
    |s:R,u:Seq<u8>,a:A,e:app::Action<nat>,b:Option<bool>,k:bool|{
        let (r,event)=arrival(s,u,a,e,b,k);
        (r,match event {Some(v)=>Some((v,e.observation)),None=>None})
    }
}


pub open spec fn metered<M,A,T>(plan:Plan<M,A,T>,cost:spec_fn(Charge)->nat)
    ->receipt::Drive<Machine<M>,A,T,nat> {
    |m:Machine<M>,b:Option<bool>,stamp:receipt::Stamp,a:A,t:T| {
        let step=plan(m.0,b,stamp,a,t);
        let total=m.1+cost(step.1.observation);
        ((step.0,total),app::Action{op:step.1.op,observation:total})
    }
}

#[verifier::reject_recursive_types(M)]
#[verifier::reject_recursive_types(R)]
#[verifier::reject_recursive_types(A)]
#[verifier::reject_recursive_types(T)]
pub struct Model<M,R,A,T> {
    pub profile:gate::Profile,pub plan:Plan<M,A,T>,pub census:Census<M,R,A,T>,
    pub arrival:Arrival<R,A>,pub done:app::Finish<bool>,
    pub weights:Seq<f32>,pub address:j::Address,
}
pub open spec fn native<M,R,A,T>(z:Model<M,R,A,T>)
    ->j::World<State<M,R>,(bool,T),Public,Request,A> {
    |s:State<M,R>,u:Request,a:A,c:(bool,T)|{
        let cost=|step:Charge| {
            let actual=(z.census)(s,u,a,c,step);
            charge(z.profile,actual.frame@,actual.charge)
        };
        receipt::sealed_recipient(receipt::real(metered(z.plan,cost),receiver(z.arrival),qwen::evaluator(z.weights),
            z.done,z.address),z.address,|b|crate::sealed_reader::text(b))(s,u,a,c)
    }
}
pub type KernelCensus<M,R,A,T>=spec_fn(State<M,R>,Request,A,(bool,T),Charge)->KernelCut;
pub open spec fn audited<M,R,A,T>(z:Model<M,R,A,T>,observed:KernelCensus<M,R,A,T>)->Model<M,R,A,T> {
    Model{census:|s,u,a,c,planned|normalize(observed(s,u,a,c,planned)),..z}
}
pub proof fn observed_count<M,R,A,T>(z:Model<M,R,A,T>,f:KernelCensus<M,R,A,T>,s:State<M,R>,
    u:Request,a:A,c:(bool,T))
    ensures ({
        let planned=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
        let actual=f(s,u,a,c,planned);
        let x=native(audited(z,f))(s,u,a,c);
        generate::step_window(actual.service,actual.step) && stage::supported(actual.native_stage) ==> x.1.0.0==s.0.core.machine.1+entry::cost(actual.entry)+genuine::cost(actual.genuine)+callback::cost(actual.callback)+reads::cost(actual.fixed_reads)+aead(actual)+stage::raw(actual.native_stage)+actual.other+worker::count(actual.worker)+
            writer_count(actual.writer_frame@,actual.writer)+generate::count(actual.service)+generate::steps(actual.service,actual.step)+
            gate::raw_window(z.profile,actual.decoder_frame@,actual.decoder)+tokenizer_count(actual.tokenizer)
    })
{
    let planned=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
    let actual=f(s,u,a,c,planned);
    if generate::step_window(actual.service,actual.step) && stage::supported(actual.native_stage) {native_charge(z.profile,actual);}
}
pub open spec fn ideal<M,R,A,T>(z:Model<M,R,A,T>)
    ->j::World<((receipt::Ideal<R>,receipt::Sim<Machine<M>>),receipt::SealedReader),(bool,T),Public,Request,A> {
    receipt::sealed_recipient(receipt::simulator(metered(z.plan,|c|public_cost(z.profile,c)),receiver(z.arrival),qwen::evaluator(z.weights),
        z.done,z.address),z.address,|b|crate::sealed_reader::text(b))
}

// No equality of frames, plaintexts or native instruction traces is required.
// The decoder may execute different return classes whenever their charges agree.
// The counts for each caller, decoder and writer window and residual work have to meet
// the public plan. Linking cumulative hardware counts also requires consecutive
// disjoint windows of each enrolled invocation; generate::ledger checks that sum.
pub open spec fn covered<M,R,A,T>(z:Model<M,R,A,T>,s:State<M,R>,u:Request,a:A,c:(bool,T))->bool {
    let machine=s.0.core.machine.0;
    let planned=(z.plan)(machine,s.0.core.latch,s.0.seen,a,c.1).1.observation;
    let actual=(z.census)(s,u,a,c,planned);
    &&& worker::count(actual.charge.worker)==worker::count(planned.worker)
    &&& tokenizer_count(actual.charge.tokenizer)==tokenizer_count(planned.tokenizer)
    &&& actual.charge.entry==planned.entry
    &&& actual.charge.genuine==planned.genuine
    &&& actual.charge.callback==planned.callback
    &&& actual.charge.fixed_reads==planned.fixed_reads
    &&& actual.charge.aead==planned.aead
    &&& actual.charge.native_stage==planned.native_stage
    &&& actual.charge.other==planned.other
    &&& public_writer(actual.charge.window)==public_writer(planned.window)
    &&& generate::steps(actual.charge.service,actual.charge.step)==generate::steps(planned.service,planned.step)
    &&& generate::count(actual.charge.service)==generate::count(planned.service)
    &&& gate_cost(z.profile,actual.charge.gate)==gate_cost(z.profile,planned.gate)
}
pub proof fn round<M,R,A,T>(z:Model<M,R,A,T>,s:State<M,R>,u:Request,a:A,c:(bool,T))
    requires receipt::valid(s.0),covered(z,s,u,a,c),
    ensures ({
        let x=native(z)(s,u,a,c);
        let y=ideal(z)((receipt::corresponding(s.0),s.1),u,a,c);
        &&& x.1.1 matches Some(count) ==> count==x.1.0.0
        &&& receipt::valid(x.0.0)
        &&& y==((receipt::corresponding(x.0.0),x.0.1),x.1,x.2)
    })
{
    let planned=(z.plan)(s.0.core.machine.0,s.0.core.latch,s.0.seen,a,c.1).1.observation;
    let actual=(z.census)(s,u,a,c,planned);
    same_writer_count(z.profile,actual.frame,actual.charge);
    receipt::one_step(metered(z.plan,|step|public_cost(z.profile,step)),receiver(z.arrival),qwen::evaluator(z.weights),
        z.done,z.address,s.0,u.0,a,c);
}
pub open spec fn reached<M,R,A,T>(z:Model<M,R,A,T>,s:State<M,R>,env:j::Env<Public,Request>,host:j::Host<Public,A>,
    h:j::History<Public>,tape:Seq<(bool,T)>)->bool decreases tape.len() {
    if tape.len()==0 || env(h).is_none() {true} else {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);
        let x=j::advance(native(z),host,s,h,cmd,tape[0]);
        covered(z,s,cmd.0,a,tape[0]) && reached(z,x.0,env,host,h.push(x.1),tape.skip(1))
    }
}
pub proof fn stopped<M,R,A,T>(z:Model<M,R,A,T>,s:State<M,R>,env:j::Env<Public,Request>,host:j::Host<Public,A>,
    h:j::History<Public>,tape:Seq<(bool,T)>)
    requires receipt::valid(s.0),reached(z,s,env,host,h,tape),
    ensures j::run(native(z),env,host,s,h,tape)==
        j::run(ideal(z),env,host,(receipt::corresponding(s.0),s.1),h,tape),
    decreases tape.len(),
{
    if tape.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        round(z,s,cmd.0,host(j::host_history(h),cmd.1),tape[0]);
        let x=j::advance(native(z),host,s,h,cmd,tape[0]);
        stopped(z,x.0,env,host,h.push(x.1),tape.skip(1));
    }
}

// In the isolated count model all progress windows and other instruction
// budgets come from the public plan. The protected implementation still
// chooses the genuine frame using its private state, input and coins.
pub open spec fn scheduled<M,R,A,T>(z:Model<M,R,A,T>)->Model<M,R,A,T> {
    Model{census:|s:State<M,R>,u:Request,a:A,c:(bool,T),step:Charge|
        Native{frame:(z.census)(s,u,a,c,step).frame,charge:step},..z}
}

pub proof fn scheduled_cuts<M,R,A,T>(z:Model<M,R,A,T>,s:State<M,R>,env:j::Env<Public,Request>,
    host:j::Host<Public,A>,h:j::History<Public>,tape:Seq<(bool,T)>)
    ensures reached(scheduled(z),s,env,host,h,tape),
    decreases tape.len(),
{
    if tape.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();
        let x=j::advance(native(scheduled(z)),host,s,h,cmd,tape[0]);
        scheduled_cuts(z,x.0,env,host,h.push(x.1),tape.skip(1));
    }
}

// Fix the simulator's public seed tape outside the distribution over protected
// receiver state, private evaluation coins and adaptive parties. Equality for
// every public tape also permits any independently sampled mixture of them.
pub type Trial<R,A>=j::Trial<R,bool,Public,Request,A>;
pub open spec fn vote<M,R,A,T>(z:Model<M,R,A,T>,m:M,seeds:spec_fn(nat)->T,e:Trial<R,A>,genuine:bool)->nat {
    let s=receipt::Real{core:app::Real{machine:(m,0nat),worker:app::empty(),latch:None,consumed:false},
        receiver:e.state,seen:None};
    let tape=Seq::new(e.tape.len(),|i:int|(e.tape[i],seeds(i as nat)));
    let history=if genuine {
        j::run(native(scheduled(z)),e.env,e.host,(s,receipt::SealedReader::Waiting),seq![],tape)
    } else {
        j::run(ideal(z),e.env,e.host,(receipt::corresponding(s),receipt::SealedReader::Waiting),seq![],tape)
    };
    if (e.test)(history) {1} else {0}
}
pub proof fn isolated_epoch<M,R,A,T>(z:Model<M,R,A,T>,m:M,seeds:spec_fn(nat)->T,law:prob::Law<Trial<R,A>>)
    requires prob::weight(law)>0,
    ensures ({
        let left=prob::expectation(law,|e|vote(z,m,seeds,e,true));
        let right=prob::expectation(law,|e|vote(z,m,seeds,e,false));
        let weight=prob::weight(law) as real;
        (left as real)/weight-(right as real)/weight==0real
    }),
{
    let left=|e:Trial<R,A>|vote(z,m,seeds,e,true);
    let right=|e:Trial<R,A>|vote(z,m,seeds,e,false);
    assert forall|e:Trial<R,A>| #[trigger] left(e)==right(e) by {
        let s=receipt::Real{core:app::Real{machine:(m,0nat),worker:app::empty(),latch:None,consumed:false},
            receiver:e.state,seen:None};
        let tape=Seq::new(e.tape.len(),|i:int|(e.tape[i],seeds(i as nat)));
        scheduled_cuts(z,(s,receipt::SealedReader::Waiting),e.env,e.host,seq![],tape);
        stopped(scheduled(z),(s,receipt::SealedReader::Waiting),e.env,e.host,seq![],tape);
    }
    prob::agree(law,left,right);
}

}
