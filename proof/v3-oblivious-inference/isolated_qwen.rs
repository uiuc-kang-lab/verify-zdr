//! The bounded application evaluator, specialized to the two Qwen entry paths.
use crate::{isolated_application as app, isolated_counts as counts, isolated_stream as st,
    joint as j, queue_publication as port, read_risk as risk, prompt_admission as admission};
use confined_inference::{decoder::Decoder,native_float,qwen3,tokenizer,v3_prompt,v3_wire as wire};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;

verus! {
pub open spec fn request_for(user:Seq<u8>,request:Seq<u8>)->bool {
    wire::valid_request(request) && port::matches_user(user,request)
}

// Choose a representation of the admitted input once in the specification.
// Executable callers produce their own authenticated request and record.
pub open spec fn evaluator(weights:Seq<f32>)->app::Eval<bool> {
    |user:Seq<u8>,stop:bool| {
        if exists|r:Seq<u8>|request_for(user,r) {
            let request=choose|r:Seq<u8>|request_for(user,r);
            choose|out:Seq<u8>|wire::genuine(weights,request,out,stop)
        } else {
            seq![0x56u8,0x33,0x41,0x31,0,0,0,0,0,0,0,0,0,0,0,0]
        }
    }
}

pub proof fn implements(weights:Seq<f32>,user:Seq<u8>,request:Seq<u8>,record:Seq<u8>,stop:bool)
    requires request_for(user,request),wire::genuine(weights,request,record,stop),
    ensures record==evaluator(weights)(user,stop),
{
    let chosen=choose|r:Seq<u8>|request_for(user,r);
    assert(request_for(user,chosen));
    assert(wire::genuine(weights,chosen,record,stop));
    let result=choose|out:Seq<u8>|wire::genuine(weights,chosen,out,stop);
    port::canonical(weights,chosen,record,result,stop);
}

pub open spec fn tables()->bool {
    admission::tables() && admission::composition_rows()
        && admission::decomposition_rows() && admission::ascii_template()
}

// The wrappers expose the postcondition at the executable entry points.
// A failed preparation returns its tokenizer error before generation.
pub fn fixed<F:FnMut()->bool>(user:&str,decoder:&mut Decoder,logits:&mut [f32],cancelled:&mut F)
    ->(out:Result<([u8;wire::RESPONSE_BYTES],bool),tokenizer::TokenizerError>)
    requires tables(),native_float::native_model(),old(decoder).valid(),
        old(decoder).limit()>=v3_prompt::PREFILL_SLOTS+2,old(logits).len()==qwen3::VOCAB,
        forall|f:F| f.requires(()),
    ensures out.is_ok()==(user.spec_bytes().len()<=v3_prompt::INPUT_BYTES),
        out matches Ok((record,stop)) ==> record@==evaluator(old(decoder).model_weights())(user.spec_bytes(),stop),
{
    let request=port::client_request(user)?;
    let ghost weights=decoder.model_weights();
    let mut record=[0u8;wire::RESPONSE_BYTES];
    let stop=wire::evaluate(decoder,logits,&request,&mut record,cancelled);
    proof { implements(weights,user.spec_bytes(),request@,record@,stop); }
    Ok((record,stop))
}

pub fn ordinary<F:FnMut()->bool>(user:&str,decoder:&mut Decoder,logits:&mut [f32],cancelled:F)
    ->(out:Result<([u8;wire::RESPONSE_BYTES],bool),tokenizer::TokenizerError>)
    requires tables(),native_float::native_model(),old(decoder).valid(),
        old(decoder).limit()>=v3_prompt::PREFILL_SLOTS+2,old(logits).len()==qwen3::VOCAB,
        forall|f:F| f.requires(()),
    ensures out.is_ok()==(user.spec_bytes().len()<=v3_prompt::INPUT_BYTES),
        out matches Ok((record,stop)) ==> record@==evaluator(old(decoder).model_weights())(user.spec_bytes(),stop),
{
    let request=port::client_request(user)?;
    let ghost weights=decoder.model_weights();
    let (record,stop)=port::reference_user(decoder,user,logits,cancelled,Ghost(request@)).unwrap();
    proof { implements(weights,user.spec_bytes(),request@,record@,stop); }
    Ok((record,stop))
}

// Rendering happens after the addressed handoff. A failure record can be
// ready at cutoff and still produce no text. Successful empty text persists.
pub open spec fn render(record:Option<Seq<u8>>)->Option<Seq<u8>> {
    match record {Some(bytes)=>port::text(bytes),None=>None}
}

// Independently sampled cancellation matters to delivered text only when
// the uncancelled result has a decodable answer (including empty text).
pub proof fn independent_cancellation(weights:Seq<f32>,user:Seq<u8>,request:Seq<u8>,
    left:Seq<u8>,right:Seq<u8>,ls:bool,rs:bool)
    requires request_for(user,request),wire::genuine(weights,request,left,ls),
        wire::genuine(weights,request,right,rs),
    ensures (render(Some(left))!=render(Some(right))) ==
        (ls!=rs && port::text(if ls {right} else {left}).is_some()),
{
    if ls==rs {port::canonical(weights,request,left,right,ls);}
}
pub open spec fn ideal<M,A,T,O>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    done:app::Finish<bool>,addr:j::Address)
    ->j::World<risk::Right<M>,(bool,T),risk::Public<risk::Stamped<O>>,st::Request,A> {
    st::stream(app::simulator(counts::counter(risk::published(plan)),evaluator(weights),done,addr),
        addr,|r,record,read|st::mailbox_read(r,render(record),read))
}

pub open spec fn actual<M,A,T,O>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    effect:risk::Effect<M,A,bool,T>,encode:counts::Packet<bool>,done:app::Finish<bool>,addr:j::Address)
    ->j::World<risk::Left<M>,(bool,T),risk::Public<risk::Stamped<O>>,st::Request,A> {
    |s:risk::Left<M>,u:st::Request,a:A,c:(bool,T)| {
        let alt=risk::perturbed(plan,effect,s.0,u.0,c);
        st::stream(counts::body_world(alt,encode,evaluator(weights),done,addr),addr,
            |r,record,read|st::cursor_read(r,render(record),read))(s,u,a,c)
    }
}

pub proof fn decoded_read_budget<M,A,T,O>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    effect:risk::Effect<M,A,bool,T>,encode:counts::Packet<bool>,done:app::Finish<bool>,addr:j::Address,m:M,
    g:risk::Game<risk::Public<risk::Stamped<O>>,st::Request,A>,t:risk::Tree<(bool,T)>,
    fee:spec_fn(risk::Node)->real,d:nat,eps:real)
    requires risk::valid(t),0real<=eps<=1real, ({
        let s=app::Real{machine:(m,counts::State::Waiting),worker:app::empty(),latch:None,consumed:false};
        risk::certified(actual(weights,plan,effect,encode,done,addr),g,t,risk::discrepancy(plan,effect),
            fee,(s,(false,None)),seq![],seq![],d,eps)
    }),
    ensures ({
        let s=app::Real{machine:(m,counts::State::Waiting),worker:app::empty(),latch:None,consumed:false};
        let l=actual(weights,plan,effect,encode,done,addr);
        let r=ideal(weights,plan,done,addr);
        let gap=risk::rate(l,g,t,(s,(false,None)),seq![],seq![],d)-
            risk::rate(r,g,t,(app::corresponding(counts::project(s)),(false,None)),seq![],seq![],d);
        -eps<=gap<=eps
    }),
{
    let l=actual(weights,plan,effect,encode,done,addr);
    let r=ideal(weights,plan,done,addr);
    let bad=risk::discrepancy(plan,effect);
    let rel=|s:risk::Left<M>,v:risk::Right<M>|risk::matches_state(s,v);
    assert forall|s:risk::Left<M>,v:risk::Right<M>,u:st::Request,a:A,c:(bool,T)|
        rel(s,v) && !bad(s,u,a,c) implies {
            let x=#[trigger] l(s,u,a,c); let y=#[trigger] r(v,u,a,c);
            rel(x.0,y.0) && x.1==y.1 && x.2==y.2
        } by {
        risk::matched_handoff(plan,effect,encode,evaluator(weights),done,addr,s,v,u,a,c);
        let alt=risk::perturbed(plan,effect,s.0,u.0,c);
        let x=counts::body_world(alt,encode,evaluator(weights),done,addr)(s.0,u.0,a,c);
        st::read_step(s.1,render(st::handoff(x.2,addr)),u.1);
    }
    let s=app::Real{machine:(m,counts::State::Waiting),worker:app::empty(),latch:None,consumed:false};
    risk::stopped(l,r,rel,bad,fee,g,t,(s,(false,None)),(app::corresponding(counts::project(s)),(false,None)),
        seq![],seq![],d,eps);
}

pub proof fn decoded_bound<S,C,M,A,T,O>(world:j::World<S,C,risk::Public<risk::Stamped<O>>,st::Request,A>,
    weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,done:app::Finish<bool>,addr:j::Address,
    s:S,v:risk::Right<M>,g:risk::Game<risk::Public<risk::Stamped<O>>,st::Request,A>,
    t:risk::Tree<(C,(bool,T))>,d:nat)
    requires risk::valid(t),
    ensures ({
        let l=risk::real_coordinate(world);
        let r=risk::ideal_coordinate(ideal(weights,plan,done,addr));
        let cost=risk::first_difference(l,r,g,t,d)(s,v,seq![],seq![]);
        -cost<=risk::rate(l,g,t,s,seq![],seq![],d)-risk::rate(r,g,t,v,seq![],seq![],d)<=cost
    }),
{
    risk::observed_bound(risk::real_coordinate(world),risk::ideal_coordinate(ideal(weights,plan,done,addr)),
        g,t,s,v,seq![],seq![],d);
}
}

verus! {
pub type Answer=Result<([u8;wire::RESPONSE_BYTES],bool),tokenizer::TokenizerError>;

// The planner budgets two extra output words. The decoder borrows just the
// cache region. Allocation and the file read happen outside this function.
pub open spec fn fits(checkpoint_len:nat,cache_len:nat,logits_len:nat,budget:nat)->bool {
    let capacity=v3_prompt::PREFILL_SLOTS+2;
    let words=capacity*qwen3::LAYERS*qwen3::CACHE_RECORD_WORDS;
    &&& checkpoint_len==qwen3::PARAMETERS*2
    &&& cache_len==words && logits_len==qwen3::VOCAB
    &&& 4*(words+2)<=budget
}

pub fn from_checkpoint<F:FnMut()->bool>(checkpoint:&[u8],cache:&mut [u32],logits:&mut [f32],
    budget:usize,user:&str,reference:bool,mut cancelled:F)->(out:Option<Answer>)
    requires tables(),native_float::native_model(),forall|f:F| f.requires(()),
    ensures out.is_some()==fits(checkpoint@.len(),old(cache)@.len(),old(logits)@.len(),budget as nat),
        out matches Some(result) ==> result.is_ok()==(user.spec_bytes().len()<=v3_prompt::INPUT_BYTES),
        out matches Some(Ok((record,stop))) ==> record@==evaluator(
            confined_inference::decoder::bf16_weights(checkpoint@))(user.spec_bytes(),stop),
{
    let capacity=v3_prompt::PREFILL_SLOTS+2;
    let plan=qwen3::workspace_plan(capacity,2,budget)?;
    if cache.len()!=plan.cache_words || logits.len()!=qwen3::VOCAB {return None;}
    let mut decoder=Decoder::from_bf16_bytes(checkpoint,cache,capacity).ok()?;
    if reference {Some(ordinary(user,&mut decoder,logits,cancelled))}
    else {Some(fixed(user,&mut decoder,logits,&mut cancelled))}
}
}

use confined_boundary::artifact_loader as loader;
verus! {
// Borrow the owned bytes which passed the digest and EOF checks. The
// selected checkpoint is fixed by the caller before loading. A different
// evaluated image yields an explicit second preimage for this digest.
pub fn authenticated<L:loader::Primitives,F:FnMut()->bool>(source:&mut L,expected_digest:&[u8;32],
    Ghost(selected):Ghost<Seq<u8>>,cache:&mut [u32],logits:&mut [f32],budget:usize,
    user:&str,reference:bool,cancelled:F)->(out:Result<Option<Answer>,loader::Error<L::Error>>)
    requires tables(),native_float::native_model(),forall|f:F| f.requires(()),
        L::hash_model(selected)==*expected_digest,
    ensures out matches Ok(ready) ==> ({
        let actual=final(source).received().skip(old(source).received().len() as int);
        &&& final(source).eof() && actual.len()==qwen3::PARAMETERS*2
        &&& L::hash_model(actual)==*expected_digest
        &&& ready.is_some()==fits(actual.len(),old(cache)@.len(),old(logits)@.len(),budget as nat)
        &&& ready matches Some(result) ==> result.is_ok()==(user.spec_bytes().len()<=v3_prompt::INPUT_BYTES)
        &&& ready matches Some(Ok((record,stop))) ==> {
            &&& record@==evaluator(confined_inference::decoder::bf16_weights(actual))(user.spec_bytes(),stop)
            &&& record@!=evaluator(confined_inference::decoder::bf16_weights(selected))(user.spec_bytes(),stop)
                ==> actual!=selected && L::hash_model(actual)==L::hash_model(selected)
        }
    }),
{
    let bytes=qwen3::PARAMETERS*2;
    let image=loader::load(source,bytes,bytes,expected_digest)?;
    proof {
        assert(source.received().skip(old(source).received().len() as int) =~= image.contents());
    }
    Ok(from_checkpoint(image.bytes(),cache,logits,budget,user,reference,cancelled))
}
}

verus! {
// Transfer a bound against the resident model to the preselected model,
// for the full stopped application test. The immutable image is the one
// actually passed to the decoder. The digest law need not be injective.
pub proof fn selected_image_bound<S,C,M,A,T,O>(world:j::World<S,C,risk::Public<risk::Stamped<O>>,st::Request,A>,
    resident:Seq<u8>,selected:Seq<u8>,hash:spec_fn(Seq<u8>)->Seq<u8>,
    plan:risk::ClockPlan<M,A,T,O>,done:app::Finish<bool>,addr:j::Address,
    s:S,v:risk::Right<M>,g:risk::Game<risk::Public<risk::Stamped<O>>,st::Request,A>,
    t:risk::Tree<(C,(bool,T))>,d:nat)
    requires risk::valid(t),hash(resident)==hash(selected),
    ensures ({
        let l=risk::real_coordinate(world);
        let r=risk::ideal_coordinate(ideal(confined_inference::decoder::bf16_weights(resident),plan,done,addr));
        let target=risk::ideal_coordinate(ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr));
        let cost=risk::first_difference(l,r,g,t,d)(s,v,seq![],seq![]);
        let gap=risk::rate(l,g,t,s,seq![],seq![],d)-risk::rate(target,g,t,v,seq![],seq![],d);
        -cost<=gap<=cost || (resident!=selected && hash(resident)==hash(selected))
    }),
{
    decoded_bound(world,confined_inference::decoder::bf16_weights(resident),plan,done,addr,s,v,g,t,d);
}
}

verus! {
pub proof fn startup_bound<S,C,M,A,T,O>(world:j::World<S,C,risk::Public<risk::Stamped<O>>,st::Request,A>,
    selected:Seq<u8>,plan:risk::ClockPlan<M,A,T,O>,done:app::Finish<bool>,addr:j::Address,
    g:risk::Game<risk::Public<risk::Stamped<O>>,st::Request,A>,d:nat,n:nat,
    p:spec_fn(nat)->real,q:spec_fn(nat)->real,
    h:spec_fn(nat)->j::History<risk::Public<risk::Stamped<O>>>,
    left:spec_fn(nat)->Option<S>,right:spec_fn(nat)->Option<risk::Right<M>>,
    trees:spec_fn(nat)->risk::Tree<(C,(bool,T))>,lower:spec_fn(nat)->real,upper:spec_fn(nat)->real)
    requires risk::sum(n,p)==1real,risk::sum(n,q)==1real,
        forall|i:nat| i<n ==> 0real<=#[trigger] p(i) && 0real<=q(i),
        forall|i:nat| i<n ==> risk::valid(#[trigger] trees(i)),
        ({
            let l=risk::real_coordinate(world);
            let r=risk::ideal_coordinate(ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr));
            forall|i:nat| i<n ==> 0real<=#[trigger] lower(i)<=risk::shared_mass(p(i),q(i)) &&
                (lower(i)>0real ==> risk::launch_cost(l,r,left(i),right(i),g,trees(i),h(i),d)<=upper(i)<=1real)
        }),
    ensures ({
        let l=risk::real_coordinate(world);
        let r=risk::ideal_coordinate(ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr));
        let x=|i:nat|risk::launch_rate(l,left(i),g,trees(i),h(i),d);
        let y=|i:nat|risk::launch_rate(r,right(i),g,trees(i),h(i),d);
        let e=|i:nat|risk::launch_cost(l,r,left(i),right(i),g,trees(i),h(i),d);
        let bound=1real-risk::retained(n,p,q,e);
        &&& forall|group:spec_fn(nat)->bool,scale:real| 0real<=scale<=1real ==>
            bound<=1real-#[trigger] risk::group_credit(n,p,q,e,group,scale)
        &&& 0real<=bound<=1real-risk::partial(n,lower,upper)<=1real
        &&& -bound<=risk::avg(n,p,x)-risk::avg(n,q,y)<=bound
    }),
{
    let l=risk::real_coordinate(world);
    let r=risk::ideal_coordinate(ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr));
    let x=|i:nat|risk::launch_rate(l,left(i),g,trees(i),h(i),d);
    let y=|i:nat|risk::launch_rate(r,right(i),g,trees(i),h(i),d);
    let e=|i:nat|risk::launch_cost(l,r,left(i),right(i),g,trees(i),h(i),d);
    assert forall|i:nat| i<n implies
        0real<=#[trigger] x(i)<=1real && 0real<=y(i)<=1real && 0real<=e(i)<=1real &&
        -e(i)<=x(i)-y(i)<=e(i) by {
        risk::launch_step(l,r,left(i),right(i),g,trees(i),h(i),d);
    }
    risk::startup_overlap(n,p,q,x,y,e);
    assert forall|i:nat| i<n implies 0real<=#[trigger] lower(i)<=risk::shared_mass(p(i),q(i)) &&
        0real<=e(i)<=1real && (lower(i)>0real ==> e(i)<=upper(i)<=1real) by {
        risk::launch_step(l,r,left(i),right(i),g,trees(i),h(i),d);
    }
    assert forall|group:spec_fn(nat)->bool,scale:real| 0real<=scale<=1real implies
        #[trigger] risk::group_credit(n,p,q,e,group,scale)<=risk::retained(n,p,q,e) by {
        assert forall|i:nat| i<n implies 0real<=#[trigger] p(i) && 0real<=q(i) && 0real<=e(i)<=1real by {
            risk::launch_step(l,r,left(i),right(i),g,trees(i),h(i),d);
        }
        risk::group_overlap(n,p,q,e,group,scale);
    }
    risk::partial_overlap(n,p,q,e,lower,upper);
}
}

verus! {
// Successful descriptor duplication preserves the referenced image. Model the
// three writes in bootstrap order, including source/destination aliasing.
pub open spec fn worker_exec_slots<I>(initial:Map<int,I>, code:int, model:int, scratch:int)->Map<int,I> {
    let saved=initial.insert(scratch,initial[code]);
    let weights=saved.insert(4,saved[model]);
    weights.insert(5,weights[scratch])
}

pub proof fn worker_exec_handoff<I>(initial:Map<int,I>, code:int, model:int, scratch:int)
    requires initial.dom().contains(code),initial.dom().contains(model),
        !initial.dom().contains(scratch),scratch>=6,
    ensures worker_exec_slots(initial,code,model,scratch)[5]==initial[code],
        worker_exec_slots(initial,code,model,scratch)[4]==initial[model],
        forall|fd:int| 0<=fd<=2 && initial.dom().contains(fd) ==>
            #[trigger] worker_exec_slots(initial,code,model,scratch)[fd]==initial[fd],
{}

// A continuation after any observed launch prefix uses the enrolled image
// pair unless one of the two digest checks admits a distinct image.
pub proof fn enrolled_worker_bound<S,C,M,A,T,O>(
    execute:spec_fn(Seq<u8>,Seq<u8>)->j::World<S,C,risk::Public<risk::Stamped<O>>,st::Request,A>,
    code:Seq<u8>,worker:Seq<u8>,model:Seq<u8>,selected:Seq<u8>,hash:spec_fn(Seq<u8>)->Seq<u8>,
    plan:risk::ClockPlan<M,A,T,O>,done:app::Finish<bool>,addr:j::Address,
    s:Option<S>,v:Option<risk::Right<M>>,g:risk::Game<risk::Public<risk::Stamped<O>>,st::Request,A>,
    t:risk::Tree<(C,(bool,T))>,h:j::History<risk::Public<risk::Stamped<O>>>,d:nat)
    requires risk::valid(t),hash(code)==hash(worker),hash(model)==hash(selected),
    ensures ({
        let l=risk::real_coordinate(execute(code,model));
        let enrolled=risk::real_coordinate(execute(worker,selected));
        let r=risk::ideal_coordinate(ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr));
        let gap=risk::launch_rate(l,s,g,t,h,d)-risk::launch_rate(r,v,g,t,h,d);
        let cost=risk::launch_cost(enrolled,r,s,v,g,t,h,d);
        ||| -cost<=gap<=cost
        ||| s.is_some() && d>0 && (g.env)(h).is_some() && (t.arity)(seq![])>0 && (
            (code!=worker && hash(code)==hash(worker)) || (model!=selected && hash(model)==hash(selected)))
    }),
{
    let r=risk::ideal_coordinate(ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr));
    risk::launch_step(risk::real_coordinate(execute(worker,selected)),r,s,v,g,t,h,d);
    reveal_with_fuel(risk::rates,2);
}
}

verus! {
// The two startup supports have separate labels. On a certified edge compare
// the actual successors at a common full history, using that edge's tape law.
pub proof fn paired_startup_bound<S,C,M,A,T,O>(world:j::World<S,C,risk::Public<risk::Stamped<O>>,st::Request,A>,
    selected:Seq<u8>,plan:risk::ClockPlan<M,A,T,O>,done:app::Finish<bool>,addr:j::Address,
    g:risk::Game<risk::Public<risk::Stamped<O>>,st::Request,A>,d:nat,a:nat,b:nat,m:nat,
    p:spec_fn(nat)->real,q:spec_fn(nat)->real,w:spec_fn(nat)->real,
    l:spec_fn(nat)->nat,r:spec_fn(nat)->nat,x:spec_fn(nat)->real,y:spec_fn(nat)->real,
    lh:spec_fn(nat)->j::History<risk::Public<risk::Stamped<O>>>,
    rh:spec_fn(nat)->j::History<risk::Public<risk::Stamped<O>>>,
    left:spec_fn(nat)->Option<S>,right:spec_fn(nat)->Option<risk::Right<M>>,
    trees:spec_fn(nat)->risk::Tree<(C,(bool,T))>)
    requires risk::sum(a,p)==1real,risk::sum(b,q)==1real,
        forall|i:nat| i<a ==> risk::projected_mass(m,w,l,i)<=#[trigger] p(i) && 0real<=x(i)<=1real,
        forall|i:nat| i<b ==> risk::projected_mass(m,w,r,i)<=#[trigger] q(i) && 0real<=y(i)<=1real,
        ({
            let real_world=risk::real_coordinate(world);
            let ideal_world=risk::ideal_coordinate(ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr));
            forall|j:nat| j<m ==> 0real<=w(j) && l(j)<a && r(j)<b && lh(l(j))==rh(r(j)) &&
                risk::valid(#[trigger] trees(j)) &&
                x(l(j))==risk::launch_rate(real_world,left(l(j)),g,trees(j),lh(l(j)),d) &&
                y(r(j))==risk::launch_rate(ideal_world,right(r(j)),g,trees(j),rh(r(j)),d)
        }),
    ensures ({
        let real_world=risk::real_coordinate(world);
        let ideal_world=risk::ideal_coordinate(ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr));
        let e=|j:nat|risk::launch_cost(real_world,ideal_world,left(l(j)),right(r(j)),g,trees(j),lh(l(j)),d);
        let bound=1real-risk::avg(m,w,|j:nat|1real-e(j));
        -bound<=risk::avg(a,p,x)-risk::avg(b,q,y)<=bound
    }),
{
    let real_world=risk::real_coordinate(world);
    let ideal_world=risk::ideal_coordinate(ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr));
    let e=|j:nat|risk::launch_cost(real_world,ideal_world,left(l(j)),right(r(j)),g,trees(j),lh(l(j)),d);
    assert forall|j:nat| j<m implies 0real<=#[trigger] w(j) && l(j)<a && r(j)<b &&
            -e(j)<=x(l(j))-y(r(j))<=e(j) by {
        risk::launch_step(real_world,ideal_world,left(l(j)),right(r(j)),g,trees(j),lh(l(j)),d);
    }
    risk::transport_bound(a,b,m,p,q,w,l,r,x,y,e);
}
}

verus! {
// Pair-specific rates may differ across a split when their weighted outcomes fit.
pub proof fn mixed_startup_bound<S,C,M,A,T,O>(world:j::World<S,C,risk::Public<risk::Stamped<O>>,st::Request,A>,
    selected:Seq<u8>,plan:risk::ClockPlan<M,A,T,O>,done:app::Finish<bool>,addr:j::Address,
    g:risk::Game<risk::Public<risk::Stamped<O>>,st::Request,A>,d:nat,a:nat,b:nat,m:nat,
    p:spec_fn(nat)->real,q:spec_fn(nat)->real,w:spec_fn(nat)->real,
    l:spec_fn(nat)->nat,r:spec_fn(nat)->nat,x:spec_fn(nat)->real,y:spec_fn(nat)->real,
    lh:spec_fn(nat)->j::History<risk::Public<risk::Stamped<O>>>,
    rh:spec_fn(nat)->j::History<risk::Public<risk::Stamped<O>>>,
    left:spec_fn(nat)->Option<S>,right:spec_fn(nat)->Option<risk::Right<M>>,
    trees:spec_fn(nat)->risk::Tree<(C,(bool,T))>)
    requires risk::sum(a,p)==1real,risk::sum(b,q)==1real,
        ({
            let real_world=risk::real_coordinate(world);
            let ideal_world=risk::ideal_coordinate(ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr));
            let u=|j:nat|risk::launch_rate(real_world,left(l(j)),g,trees(j),lh(l(j)),d);
            let v=|j:nat|risk::launch_rate(ideal_world,right(r(j)),g,trees(j),rh(r(j)),d);
            &&& risk::outcome_fits(a,m,w,l,u,p,x) && risk::outcome_fits(b,m,w,r,v,q,y)
            &&& forall|j:nat| j<m ==> 0real<=w(j) && l(j)<a && r(j)<b && lh(l(j))==rh(r(j)) &&
                risk::launch_law(real_world,left(l(j)),g,#[trigger] trees(j),lh(l(j)),d) &&
                risk::launch_law(ideal_world,right(r(j)),g,trees(j),rh(r(j)),d)
        }),
    ensures ({
        let real_world=risk::real_coordinate(world);
        let ideal_world=risk::ideal_coordinate(ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr));
        let e=|j:nat|risk::launch_cost(real_world,ideal_world,left(l(j)),right(r(j)),g,trees(j),lh(l(j)),d);
        let bound=1real-risk::avg(m,w,|j:nat|1real-e(j));
        -bound<=risk::avg(a,p,x)-risk::avg(b,q,y)<=bound
    }),
{
    let real_world=risk::real_coordinate(world);
    let ideal_world=risk::ideal_coordinate(ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr));
    let e=|j:nat|risk::launch_cost(real_world,ideal_world,left(l(j)),right(r(j)),g,trees(j),lh(l(j)),d);
    let u=|j:nat|risk::launch_rate(real_world,left(l(j)),g,trees(j),lh(l(j)),d);
    let v=|j:nat|risk::launch_rate(ideal_world,right(r(j)),g,trees(j),rh(r(j)),d);
    assert forall|j:nat| j<m implies 0real<=#[trigger] w(j) && l(j)<a && r(j)<b &&
            -e(j)<=u(j)-v(j)<=e(j) by {
        risk::reached_launch_step(real_world,ideal_world,left(l(j)),right(r(j)),g,trees(j),lh(l(j)),d);
    }
    risk::mixture_bound(a,b,m,p,q,w,l,r,x,y,u,v,e);
}
}

verus! {
// Evaluate the original real and selected-checkpoint ideal trees separately.
pub proof fn exact_checkpoint_gap<S,C,M,A,T,O>(world:j::World<S,C,risk::Public<risk::Stamped<O>>,st::Request,A>,
    selected:Seq<u8>,plan:risk::ClockPlan<M,A,T,O>,done:app::Finish<bool>,addr:j::Address,
    g:risk::Game<risk::Public<risk::Stamped<O>>,st::Request,A>,lt:risk::Tree<C>,rt:risk::Tree<(bool,T)>,
    s:S,v:risk::Right<M>,d:nat,labels:Seq<j::History<risk::Public<risk::Stamped<O>>>>,
    index:spec_fn(j::History<risk::Public<risk::Stamped<O>>>)->nat,left:risk::TerminalRows,right:risk::TerminalRows)
    requires ({
        let r=ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr);
        &&& risk::terminal_rows(world,g,lt,s,seq![],seq![],d,labels,index,left)
        &&& risk::terminal_rows(r,g,rt,v,seq![],seq![],d,labels,index,right)
        &&& risk::reached_law(world,g,lt,s,seq![],seq![],d) && risk::reached_law(r,g,rt,v,seq![],seq![],d)
    }),
    ensures ({
        let root=Seq::<nat>::empty();
        let r=ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr);
        let cost=1real-risk::common_total(labels.len(),left(root),right(root));
        let best=risk::best_stopped(g,index,left(root),right(root));
        let gap=risk::rate(world,g,lt,s,seq![],root,d)-risk::rate(r,g,rt,v,seq![],root,d);
        &&& forall|l:spec_fn(nat)->real,r:spec_fn(nat)->real,x:spec_fn(nat)->real,y:spec_fn(nat)->real|
            #[trigger] risk::prediction_floors(labels.len(),left(root),l,x) &&
            #[trigger] risk::prediction_floors(labels.len(),right(root),r,y) ==>
            cost<=1real-risk::common_total(labels.len(),l,r)+risk::sum(labels.len(),x)+risk::sum(labels.len(),y)
        &&& forall|l:spec_fn(nat)->real,r:spec_fn(nat)->real,x:spec_fn(nat)->real,y:spec_fn(nat)->real,a:real,b:real|
            #[trigger] risk::capped_predictions(labels.len(),left(root),l,x,a) && #[trigger] risk::capped_predictions(labels.len(),right(root),r,y,b) ==>
            cost<=1real-risk::common_total(labels.len(),risk::corrected_prediction(l,a),risk::corrected_prediction(r,b))
        &&& forall|m:nat,f:spec_fn(nat)->nat,u:spec_fn(nat)->real,v:spec_fn(nat)->real|
            #[trigger] risk::relative_history_budget(labels.len(),m,f,u,v,left(root),right(root)) ==>
            cost<=1real-risk::common_total(m,u,v)
        &&& forall|a:spec_fn(nat)->real,b:spec_fn(nat)->real,u:spec_fn(nat)->real,v:spec_fn(nat)->real|
            #[trigger] risk::ticket_rows(labels.len(),left(root),right(root),a,b,u,v) ==> {
                let n=labels.len();
                cost<=1real-risk::common_total(n,a,b)+risk::sum(n,a)-risk::sum(n,u)+risk::sum(n,b)-risk::sum(n,v)
            }
        &&& forall|k:nat,l:real,u:real,a:spec_fn(nat)->real,b:spec_fn(nat)->real| k<=labels.len() &&
            #[trigger] risk::group_components(k,left(root),right(root),l,u,a,b) ==>
            cost<=1real-risk::shared_mass(l,u)*risk::common_total(k,a,b)
        &&& forall|l:spec_fn(nat)->real,r:spec_fn(nat)->real|
            #[trigger] risk::atom_floors(labels.len(),left(root),right(root),l,r) ==>
                cost<=1real-risk::common_total(labels.len(),l,r)
        &&& forall|pl:spec_fn(nat)->real,pu:spec_fn(nat)->real,ql:spec_fn(nat)->real,qu:spec_fn(nat)->real,limit:real|
            #[trigger] risk::interval_certificate(labels.len(),left(root),right(root),pl,pu,ql,qu,limit) ==> cost<=limit
        &&& forall|k:nat,pl:spec_fn(nat)->real,pu:spec_fn(nat)->real,ql:spec_fn(nat)->real,qu:spec_fn(nat)->real,limit:real|
            k<=labels.len() && #[trigger] risk::interval_certificate(k+2,risk::separate_tail(k,left(root),true),
                risk::separate_tail(k,right(root),false),pl,pu,ql,qu,limit) ==> cost<=limit
        &&& forall|audit:risk::Tree<bool>,trials:nat,k:int|
            risk::audit_pairs(audit,root,trials,labels.len(),left(root),right(root)) ==>
                #[trigger] risk::mismatch_tail(audit,root,trials,k)<=risk::binomial_cdf(trials,k,cost)
        &&& forall|audit:risk::Tree<bool>,trials:nat,k:int,delta:real|
            #[trigger] risk::approximate_audit(audit,root,trials,labels.len(),left(root),right(root),delta) &&
            0real<=delta<=cost ==> #[trigger] risk::mismatch_tail(audit,root,trials,k)<=risk::binomial_cdf(trials,k,cost-delta)
        &&& forall|rows:Seq<risk::PrefixContinuation>| risk::prefix_credit(rows).0<=labels.len() &&
            #[trigger] risk::prefix_components(rows,left(root),right(root)) ==> cost<=1real-risk::prefix_credit(rows).1
        &&& forall|bands:Seq<risk::HistoryBand>,exact:bool|
            risk::band_totals(bands).0<=labels.len() && #[trigger] risk::band_rows(bands,left(root),right(root),exact) ==> {
                &&& cost<=1real-risk::band_totals(bands).1
                &&& exact && risk::band_totals(bands).0==labels.len() ==> cost==1real-risk::band_totals(bands).1
            }
        &&& forall|rows:Seq<risk::CapacityBand>| risk::capacity_totals(rows).0<=labels.len() &&
            #[trigger] risk::capacity_rows(rows,left(root),right(root)) ==> cost<=1real-risk::capacity_totals(rows).1
        &&& forall|n:nat,pairs:spec_fn(nat)->risk::ReceiverPair| 2*n<=labels.len() &&
            #[trigger] risk::receiver_pairs(n,pairs,left(root),right(root)) ==>
            cost<=1real-risk::sum(n,|i:nat|risk::receiver_credit(pairs(i)))
        &&& -cost<=gap<=cost
        &&& risk::rate(world,best,lt,s,seq![],root,d)-risk::rate(r,best,rt,v,seq![],root,d)==cost
    }),
{
    let r=ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr);
    risk::exact_stopped_gap(world,r,g,lt,rt,s,v,seq![],seq![],d,labels,index,left,right);
    let root=Seq::<nat>::empty();let p=left(root);let q=right(root);
    risk::stopped_table_law(world,g,lt,s,seq![],root,d,labels,index,left);
    risk::stopped_table_law(r,g,rt,v,seq![],root,d,labels,index,right);
    risk::tv_range(labels.len(),p,q);
    let cost=1real-risk::common_total(labels.len(),p,q);
    assert forall|l:spec_fn(nat)->real,r:spec_fn(nat)->real,x:spec_fn(nat)->real,y:spec_fn(nat)->real|
        #[trigger] risk::prediction_floors(labels.len(),p,l,x) && #[trigger] risk::prediction_floors(labels.len(),q,r,y)
        implies cost<=1real-risk::common_total(labels.len(),l,r)+risk::sum(labels.len(),x)+risk::sum(labels.len(),y) by {
        risk::prediction_overlap(labels.len(),p,q,l,r,x,y);
    }
    assert forall|l:spec_fn(nat)->real,r:spec_fn(nat)->real,x:spec_fn(nat)->real,y:spec_fn(nat)->real,a:real,b:real|
            #[trigger] risk::capped_predictions(labels.len(),p,l,x,a) && #[trigger] risk::capped_predictions(labels.len(),q,r,y,b) implies
        cost<=1real-risk::common_total(labels.len(),risk::corrected_prediction(l,a),risk::corrected_prediction(r,b)) by {
        risk::corrected_rows(labels.len(),p,l,x,a);
        risk::corrected_rows(labels.len(),q,r,y,b);
        risk::atom_overlap(labels.len(),p,q,risk::corrected_prediction(l,a),risk::corrected_prediction(r,b));
    }
    assert forall|m:nat,f:spec_fn(nat)->nat,u:spec_fn(nat)->real,v:spec_fn(nat)->real|
        #[trigger] risk::relative_history_budget(labels.len(),m,f,u,v,p,q) implies cost<=1real-risk::common_total(m,u,v) by {
        risk::relative_history_overlap(labels.len(),m,f,u,v,p,q);
    }
    assert forall|a:spec_fn(nat)->real,b:spec_fn(nat)->real,u:spec_fn(nat)->real,v:spec_fn(nat)->real|
        #[trigger] risk::ticket_rows(labels.len(),p,q,a,b,u,v) implies {
            let n=labels.len();
            cost<=1real-risk::common_total(n,a,b)+risk::sum(n,a)-risk::sum(n,u)+risk::sum(n,b)-risk::sum(n,v)
        } by {risk::ticket_overlap(labels.len(),p,q,a,b,u,v);}
    assert forall|k:nat,l:real,u:real,a:spec_fn(nat)->real,b:spec_fn(nat)->real| k<=labels.len() &&
        #[trigger] risk::group_components(k,p,q,l,u,a,b) implies cost<=1real-risk::shared_mass(l,u)*risk::common_total(k,a,b) by {
        risk::component_overlap(k,p,q,l,u,a,b);
        risk::prefix_mass(k,labels.len(),p,q);
    }
    assert forall|l:spec_fn(nat)->real,r:spec_fn(nat)->real|
        #[trigger] risk::atom_floors(labels.len(),p,q,l,r) implies cost<=1real-risk::common_total(labels.len(),l,r) by {
        risk::atom_overlap(labels.len(),p,q,l,r);
    }
    assert forall|rows:Seq<risk::PrefixContinuation>| risk::prefix_credit(rows).0<=labels.len() &&
        #[trigger] risk::prefix_components(rows,p,q) implies cost<=1real-risk::prefix_credit(rows).1 by {
        risk::prefix_continuation_overlap(rows,p,q);
        risk::prefix_mass(risk::prefix_credit(rows).0,labels.len(),p,q);
    }
    assert forall|rows:Seq<risk::CapacityBand>| risk::capacity_totals(rows).0<=labels.len() &&
        #[trigger] risk::capacity_rows(rows,p,q) implies cost<=1real-risk::capacity_totals(rows).1 by {
        risk::capacity_overlap(rows,p,q);
        risk::prefix_mass(risk::capacity_totals(rows).0,labels.len(),p,q);
    }
    assert forall|n:nat,pairs:spec_fn(nat)->risk::ReceiverPair| 2*n<=labels.len() &&
        #[trigger] risk::receiver_pairs(n,pairs,p,q) implies
        cost<=1real-risk::sum(n,|i:nat|risk::receiver_credit(pairs(i))) by {
        risk::receiver_pair_budget(n,pairs,p,q);
        risk::prefix_mass(2*n,labels.len(),p,q);
    }
    assert forall|bands:Seq<risk::HistoryBand>,exact:bool|
        risk::band_totals(bands).0<=labels.len() && #[trigger] risk::band_rows(bands,p,q,exact) implies {
            &&& cost<=1real-risk::band_totals(bands).1
            &&& exact && risk::band_totals(bands).0==labels.len() ==> cost==1real-risk::band_totals(bands).1
        } by {risk::history_band_bound(labels.len(),bands,p,q,exact);}
    assert forall|audit:risk::Tree<bool>,trials:nat,k:int|
        risk::audit_pairs(audit,root,trials,labels.len(),p,q) implies
        #[trigger] risk::mismatch_tail(audit,root,trials,k)<=risk::binomial_cdf(trials,k,cost) by {
        risk::audit_law(audit,root,trials,labels.len(),p,q);
        risk::paired_sample_tail(audit,root,trials,k,cost);
    }
    assert forall|audit:risk::Tree<bool>,trials:nat,k:int,delta:real|
        #[trigger] risk::approximate_audit(audit,root,trials,labels.len(),p,q,delta) &&
        0real<=delta<=cost implies #[trigger] risk::mismatch_tail(audit,root,trials,k)<=risk::binomial_cdf(trials,k,cost-delta) by {
        risk::approximate_audit_law(audit,root,trials,labels.len(),p,q,delta,cost-delta);
        risk::paired_sample_tail(audit,root,trials,k,cost-delta);
    }
    assert forall|pl:spec_fn(nat)->real,pu:spec_fn(nat)->real,ql:spec_fn(nat)->real,qu:spec_fn(nat)->real,limit:real|
        #[trigger] risk::interval_certificate(labels.len(),p,q,pl,pu,ql,qu,limit) implies
            1real-risk::common_total(labels.len(),p,q)<=limit by {
        risk::interval_cost(labels.len(),p,q,pl,pu,ql,qu,limit);
    }
    assert forall|k:nat,pl:spec_fn(nat)->real,pu:spec_fn(nat)->real,ql:spec_fn(nat)->real,qu:spec_fn(nat)->real,limit:real|
        k<=labels.len() && #[trigger] risk::interval_certificate(k+2,risk::separate_tail(k,p,true),
            risk::separate_tail(k,q,false),pl,pu,ql,qu,limit) implies 1real-risk::common_total(labels.len(),p,q)<=limit by {
        risk::open_interval_cost(k,labels.len(),p,q,pl,pu,ql,qu,limit);
    }
}
}

verus! {
pub proof fn uniform_checkpoint_gap<S,C,M,A,T,O>(world:j::World<S,C,risk::Public<risk::Stamped<O>>,st::Request,A>,
    selected:Seq<u8>,plan:risk::ClockPlan<M,A,T,O>,done:app::Finish<bool>,addr:j::Address,
    lt:risk::Tree<C>,rt:risk::Tree<(bool,T)>,s:S,v:risk::Right<M>,allow:spec_fn(st::Request,A)->bool,d:nat,limit:real)
    requires risk::bounded_kernel(lt,seq![],d),risk::bounded_kernel(rt,seq![],d),risk::strategy_certificate(world,
        ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr),lt,rt,allow,d)(s,v,seq![],seq![],limit),
    ensures forall|g:risk::Game<risk::Public<risk::Stamped<O>>,st::Request,A>| #[trigger] risk::allowed_game(g,allow) ==> {
        let r=ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr);
        -limit<=risk::rate(world,g,lt,s,seq![],seq![],d)-risk::rate(r,g,rt,v,seq![],seq![],d)<=limit
    },
{
    let r=ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr);
    assert forall|g:risk::Game<risk::Public<risk::Stamped<O>>,st::Request,A>| #[trigger] risk::allowed_game(g,allow) implies
        -limit<=risk::rate(world,g,lt,s,seq![],seq![],d)-risk::rate(r,g,rt,v,seq![],seq![],d)<=limit by {
        risk::bounded_reached(world,g,lt,s,seq![],seq![],d);
        risk::bounded_reached(r,g,rt,v,seq![],seq![],d);
        risk::all_strategy_bound(world,r,lt,rt,s,v,seq![],seq![],seq![],allow,d,limit,g);
    }
}
}

verus! {
pub proof fn counted_checkpoint_gap<S,C,M,A,T,O>(world:j::World<S,C,risk::Public<risk::Stamped<O>>,st::Request,A>,
    selected:Seq<u8>,plan:risk::ClockPlan<M,A,T,O>,done:app::Finish<bool>,addr:j::Address,
    lt:risk::Tree<C>,rt:risk::Tree<(bool,T)>,s:S,v:risk::Right<M>,allow:spec_fn(st::Request,A)->bool,
    rel:risk::OpportunityRelation<S,risk::Right<M>>,remaining:nat,err:real,d:nat)
    requires 0real<=err<=1real,risk::bounded_kernel(lt,seq![],d),risk::bounded_kernel(rt,seq![],d),
        rel(s,v,seq![],seq![],remaining),risk::counted_moves(world,
            ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr),lt,rt,allow,rel,err),
    ensures forall|g:risk::Game<risk::Public<risk::Stamped<O>>,st::Request,A>| #[trigger] risk::allowed_game(g,allow) ==> {
        let r=ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr);
        let limit=1real-risk::survival(remaining,err);
        -limit<=risk::rate(world,g,lt,s,seq![],seq![],d)-risk::rate(r,g,rt,v,seq![],seq![],d)<=limit
    },
{
    let r=ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr);
    risk::counted_certificate(world,r,lt,rt,allow,rel,err,s,v,seq![],seq![],remaining,d);
    uniform_checkpoint_gap(world,selected,plan,done,addr,lt,rt,s,v,allow,d,1real-risk::survival(remaining,err));
}
}

verus! {
pub proof fn session_checkpoint_gap<S,C,M,A,T,O>(world:j::World<S,C,risk::Public<risk::Stamped<O>>,st::Request,A>,
    selected:Seq<u8>,plan:risk::ClockPlan<M,A,T,O>,done:app::Finish<bool>,addr:j::Address,
    left:risk::Session<S,C,risk::Public<risk::Stamped<O>>>,
    right:risk::Session<risk::Right<M>,(bool,T),risk::Public<risk::Stamped<O>>>,
    allow:spec_fn(st::Request,A)->bool,n:nat,d:nat,e:spec_fn(nat)->real)
    requires risk::session_certificate(world,ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr),
        left,right,allow,n,d,e),
    ensures forall|g:risk::Game<risk::Public<risk::Stamped<O>>,st::Request,A>| #[trigger] risk::allowed_game(g,allow) ==> {
        let r=ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr);
        let bound=1real-risk::retained(n,left.mass,right.mass,e);
        -bound<=risk::session_rate(world,g,left,n,d)-risk::session_rate(r,g,right,n,d)<=bound
    },
{
    let r=ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr);
    let bound=1real-risk::retained(n,left.mass,right.mass,e);
    assert forall|g:risk::Game<risk::Public<risk::Stamped<O>>,st::Request,A>| #[trigger] risk::allowed_game(g,allow) implies
        -bound<=risk::session_rate(world,g,left,n,d)-risk::session_rate(r,g,right,n,d)<=bound by {
        risk::session_bound(world,r,left,right,allow,n,d,e,g);
    }
}
}

verus! {
pub proof fn unpaired_checkpoint_gap<S,C,M,A,T,O>(world:j::World<S,C,risk::Public<risk::Stamped<O>>,st::Request,A>,
    selected:Seq<u8>,plan:risk::ClockPlan<M,A,T,O>,done:app::Finish<bool>,addr:j::Address,
    g:risk::Game<risk::Public<risk::Stamped<O>>,st::Request,A>,lt:risk::Tree<C>,rt:risk::Tree<(bool,T)>,
    s:S,v:risk::Right<M>,d:nat,labels:Seq<j::History<risk::Public<risk::Stamped<O>>>>,
    index:spec_fn(j::History<risk::Public<risk::Stamped<O>>>)->nat,left:risk::TerminalRows,right:risk::TerminalRows,
    k:nat,cap:spec_fn(nat)->real,la:risk::GroupAudit,ra:risk::GroupAudit)
    requires ({
        let r=ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr);let root=Seq::<nat>::empty();
        let p=left(root);let q=right(root);
        &&& risk::terminal_rows(world,g,lt,s,seq![],root,d,labels,index,left)
        &&& risk::terminal_rows(r,g,rt,v,seq![],root,d,labels,index,right)
        &&& risk::reached_law(world,g,lt,s,seq![],root,d) && risk::reached_law(r,g,rt,v,seq![],root,d)
        &&& k<=labels.len() && forall|i:nat| i<k ==> p(i)<=#[trigger] cap(i) && q(i)<=cap(i)
        &&& risk::group_sampling(la,k,p) || risk::group_monitoring(la,k,p)
        &&& risk::group_sampling(ra,k,q) || risk::group_monitoring(ra,k,q)
    }),
    ensures ({
        let r=ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr);let root=Seq::<nat>::empty();
        let p=left(root);let q=right(root);
        let budget=risk::audit_miss(la,k,p)+la.inflation+risk::audit_miss(ra,k,q)+ra.inflation+risk::sum(k,cap)-1real;
        let cost=1real-risk::common_total(labels.len(),p,q);
        let gap=risk::rate(world,g,lt,s,seq![],root,d)-risk::rate(r,g,rt,v,seq![],root,d);
        &&& -cost<=gap<=cost<=budget
        &&& risk::group_sampling(la,k,p) ==> risk::group_tail(la,k,p)
        &&& risk::group_sampling(ra,k,q) ==> risk::group_tail(ra,k,q)
        &&& risk::anytime_group(la,k,p) && risk::anytime_group(ra,k,q)
        &&& risk::group_slot_tail(la,k,p) && risk::group_slot_tail(ra,k,q)
    }),
{
    let r=ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr);let root=Seq::<nat>::empty();
    exact_checkpoint_gap(world,selected,plan,done,addr,g,lt,rt,s,v,d,labels,index,left,right);
    risk::stopped_table_law(world,g,lt,s,seq![],root,d,labels,index,left);
    risk::stopped_table_law(r,g,rt,v,seq![],root,d,labels,index,right);
    risk::separate_group_audits(labels.len(),k,left(root),right(root),cap,la,ra);
}
}

verus! {
// A row's public cutoff field supplies the remembered bit. Preserve None
// on failed/absent receive rows. The initial simulator latch may be nonempty.
pub open spec fn receiver_history<O>(h:j::History<risk::Public<risk::Stamped<O>>>,initial:Option<bool>)
    ->(Option<bool>,bool) decreases h.len() {
    if h.len()==0 {(initial,true)} else {
        let (old,ok)=receiver_history(h.drop_last(),initial);
        let row=h.last().public;
        let bit=if row.1.is_some() {row.1} else {old};
        (bit,ok && (row.2.is_some() ==> row.2==bit))
    }
}

pub proof fn ideal_receiver_support<M,A,T,O>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,done:app::Finish<bool>,
    addr:j::Address,g:risk::Game<risk::Public<risk::Stamped<O>>,st::Request,A>,rt:risk::Tree<(bool,T)>,
    v:risk::Right<M>,h:j::History<risk::Public<risk::Stamped<O>>>,node:risk::Node,d:nat,
    labels:Seq<j::History<risk::Public<risk::Stamped<O>>>>,index:spec_fn(j::History<risk::Public<risk::Stamped<O>>>)->nat,
    right:risk::TerminalRows,initial:Option<bool>,k:nat)
    requires risk::terminal_rows(ideal(weights,plan,done,addr),g,rt,v,h,node,d,labels,index,right),
        receiver_history(h,initial)==(v.0.1.bit,true),k<labels.len(),!receiver_history(labels[k as int],initial).1,
    ensures right(node)(k)==0real,
    decreases d,
{
    let w=ideal(weights,plan,done,addr);
    let n=(rt.arity)(node);
    if d>0 && n>0 && (g.env)(h).is_some() {
        let mass=|i:nat|(rt.mass)(node,i);
        let x=|i:nat|right(node.push(i))(k);
        assert forall|i:nat| i<n && #[trigger] mass(i)!=0real implies x(i)==0real by {
            let next=j::advance(w,g.host,v,h,(g.env)(h).unwrap(),(rt.coin)(node,i));
            let tail=h.push(next.1);
            assert(tail.drop_last() =~= h);
            assert(tail.last()==next.1);
            assert(receiver_history(tail,initial)==(next.0.0.1.bit,true));
            ideal_receiver_support(weights,plan,done,addr,g,rt,next.0,tail,node.push(i),(d-1) as nat,
                labels,index,right,initial,k);
        }
        risk::zero_column(n,mass,x);
    }
}
}

verus! {
// A checked label contradicting the simulated cutoff cannot carry ideal
// mass. The remaining byte error term is charged to the original world.
pub proof fn receiver_checkpoint_gap<S,C,M,A,T,O>(world:j::World<S,C,risk::Public<risk::Stamped<O>>,st::Request,A>,
    selected:Seq<u8>,plan:risk::ClockPlan<M,A,T,O>,done:app::Finish<bool>,addr:j::Address,
    g:risk::Game<risk::Public<risk::Stamped<O>>,st::Request,A>,lt:risk::Tree<C>,rt:risk::Tree<(bool,T)>,
    s:S,v:risk::Right<M>,d:nat,labels:Seq<j::History<risk::Public<risk::Stamped<O>>>>,
    index:spec_fn(j::History<risk::Public<risk::Stamped<O>>>)->nat,left:risk::TerminalRows,right:risk::TerminalRows,
    k:nat,guess:spec_fn(nat)->bool)
    requires 2*k<=labels.len(), ({
        let r=ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr);
        &&& risk::terminal_rows(world,g,lt,s,seq![],seq![],d,labels,index,left)
        &&& risk::terminal_rows(r,g,rt,v,seq![],seq![],d,labels,index,right)
        &&& risk::reached_law(world,g,lt,s,seq![],seq![],d) && risk::reached_law(r,g,rt,v,seq![],seq![],d)
    }),
    ensures ({
        let root=Seq::<nat>::empty();
        let r=ideal(confined_inference::decoder::bf16_weights(selected),plan,done,addr);
        let p=left(root);let q=right(root);
        let gap=risk::rate(world,g,lt,s,seq![],root,d)-risk::rate(r,g,rt,v,seq![],root,d);
        let merged=1real-risk::common_total((labels.len()-k) as nat,risk::receiver_merged(k,p),risk::receiver_merged(k,q));
        let cost=merged+risk::receiver_loss(k,p,q);
        &&& -cost<=gap<=cost
        &&& cost==1real-risk::common_total(labels.len(),p,q)
        &&& cost<=merged+risk::receiver_errors(k,p,guess)+risk::receiver_errors(k,q,guess)
        &&& (forall|i:nat| i<k ==> !receiver_history(labels[2*i+if #[trigger] guess(i) {0int} else {1int}],v.0.1.bit).1)
            ==> risk::receiver_errors(k,q,guess)==0real && cost<=merged+risk::receiver_errors(k,p,guess)
    }),
{
    let root=Seq::<nat>::empty();let p=left(root);let q=right(root);
    let weights=confined_inference::decoder::bf16_weights(selected);
    let r=ideal(weights,plan,done,addr);
    risk::stopped_table_law(world,g,lt,s,seq![],root,d,labels,index,left);
    risk::stopped_table_law(r,g,rt,v,seq![],root,d,labels,index,right);
    risk::exact_stopped_gap(world,r,g,lt,rt,s,v,seq![],seq![],d,labels,index,left,right);
    risk::receiver_aggregate(labels.len(),k,p,q,guess);
    if forall|i:nat| i<k ==> !receiver_history(labels[2*i+if #[trigger] guess(i) {0int} else {1int}],v.0.1.bit).1 {
        let f=|i:nat| if guess(i) {q(2*i)} else {q(2*i+1)};
        assert forall|i:nat| i<k implies #[trigger] f(i)==0real by {
            let j=if guess(i) {2*i} else {2*i+1};
            ideal_receiver_support(weights,plan,done,addr,g,rt,v,seq![],root,d,labels,index,right,v.0.1.bit,j);
        }
        risk::zero_sum(k,f);
    }
}
}

verus! {
// Preserve the complete frame, cutoff disclosure and receive presence.
pub type ReceiverRow<O>=(counts::Frame<risk::Stamped<O>>,Option<bool>,bool);
pub type FullRow<O>=risk::Public<risk::Stamped<O>>;
pub open spec fn pack_receiver<O>(r:FullRow<O>)->ReceiverRow<O> {(r.0,r.1,r.2.is_some())}
pub open spec fn unpack_receiver<O>(old:Option<bool>,r:ReceiverRow<O>)->(Option<bool>,FullRow<O>) {
    let bit=if r.1.is_some() {r.1} else {old};
    (bit,(r.0,r.1,if r.2 {bit} else {None}))
}
pub open spec fn unpack_history<O>(initial:Option<bool>,h:j::History<ReceiverRow<O>>)
    ->(Option<bool>,j::History<FullRow<O>>) decreases h.len() {
    if h.len()==0 {(initial,seq![])} else {
        let (bit,prior)=unpack_history(initial,h.drop_last());
        let r=h.last(); let (next,public)=unpack_receiver(bit,r.public);
        (next,prior.push(j::Round{signal:r.signal,public,private:r.private}))
    }
}
// The host performs the same replay using just public rows and signals.
pub open spec fn unpack_host<O>(initial:Option<bool>,h:j::HostHistory<ReceiverRow<O>>)
    ->(Option<bool>,j::HostHistory<FullRow<O>>) decreases h.len() {
    if h.len()==0 {(initial,seq![])} else {
        let (bit,prior)=unpack_host(initial,h.drop_last());
        let (signal,r)=h.last();let (next,public)=unpack_receiver(bit,r);
        (next,prior.push((signal,public)))
    }
}
pub open spec fn packed_world<S,C,A,O>(w:j::World<S,C,FullRow<O>,st::Request,A>)
    ->j::World<S,C,ReceiverRow<O>,st::Request,A> {
    |s:S,u:st::Request,a:A,c:C| {let (next,r,private)=w(s,u,a,c);(next,pack_receiver(r),private)}
}
pub open spec fn receiver_game<A,O>(g:risk::Game<FullRow<O>,st::Request,A>,initial:Option<bool>)
    ->risk::Game<ReceiverRow<O>,st::Request,A> {
    risk::Game{env:|h| (g.env)(unpack_history(initial,h).1),
        host:|h,signal| (g.host)(unpack_host(initial,h).1,signal),
        test:|h|(g.test)(unpack_history(initial,h).1)}
}
pub open spec fn receiver_steps<S,C,A,O>(w:j::World<S,C,FullRow<O>,st::Request,A>,latch:spec_fn(S)->Option<bool>)->bool {
    forall|s:S,u:st::Request,a:A,c:C| {
        let (next,r,_)=#[trigger] w(s,u,a,c);
        unpack_receiver(latch(s),pack_receiver(r))==(latch(next),r)
    }
}

proof fn receiver_game_rate<S,C,A,O>(w:j::World<S,C,FullRow<O>,st::Request,A>,latch:spec_fn(S)->Option<bool>,
    g:risk::Game<FullRow<O>,st::Request,A>,t:risk::Tree<C>,s:S,initial:Option<bool>,
    h:j::History<FullRow<O>>,short:j::History<ReceiverRow<O>>,node:risk::Node,d:nat)
    requires receiver_steps(w,latch),unpack_history(initial,short)==(latch(s),h),
        unpack_host(initial,j::host_history(short))==(latch(s),j::host_history(h)),
    ensures risk::rate(w,g,t,s,h,node,d)==risk::rate(packed_world(w),receiver_game(g,initial),t,s,short,node,d),
    decreases d,
{
    reveal_with_fuel(risk::rates,2);
    let packed=packed_world(w);let game=receiver_game(g,initial);let n=(t.arity)(node);
    if d>0 && n>0 && (g.env)(h).is_some() {
        let prev=(d-1) as nat;
        let a=risk::children(w,g,t,risk::rates(w,g,t,prev),s,h,node);
        let b=risk::children(packed,game,t,risk::rates(packed,game,t,prev),s,short,node);
        let mass=|i:nat|(t.mass)(node,i);
        assert forall|i:nat| i<n implies #[trigger] a(i)==b(i) by {
            let cmd=(g.env)(h).unwrap();let c=(t.coin)(node,i);
            let x=j::advance(w,g.host,s,h,cmd,c);let y=j::advance(packed,game.host,s,short,cmd,c);
            let long=h.push(x.1);let reduced=short.push(y.1);
            let hp=j::host_history(reduced);let hl=j::host_history(long);
            assert(reduced.drop_last() =~= short);
            assert(hp.drop_last() =~= j::host_history(short));
            assert(hl =~= j::host_history(h).push((x.1.signal,x.1.public)));
            assert(hp.last()==(y.1.signal,y.1.public));
            receiver_game_rate(w,latch,g,t,x.0,initial,long,reduced,node.push(i),prev);
        }
        risk::finite_terms(n,|i:nat|mass(i)*a(i),|i:nat|mass(i)*b(i));
    }
}

// The two arms may use different clock plans, worker progress, trees, and
// starting machine states. Only their initially remembered bit is shared.
pub proof fn modeled_receiver_gap<M,N,A,T,V,O>(selected:Seq<u8>,lp:risk::ClockPlan<M,A,T,O>,
    rp:risk::ClockPlan<N,A,V,O>,effect:risk::Effect<M,A,bool,T>,encode:counts::Packet<bool>,
    ld:app::Finish<bool>,rd:app::Finish<bool>,addr:j::Address,g:risk::Game<FullRow<O>,st::Request,A>,
    lt:risk::Tree<(bool,T)>,rt:risk::Tree<(bool,V)>,s:risk::Left<M>,v:risk::Right<N>,d:nat)
    requires s.0.latch==v.0.1.bit,
    ensures ({
        let weights=confined_inference::decoder::bf16_weights(selected);
        let l=actual(weights,lp,effect,encode,ld,addr);let r=ideal(weights,rp,rd,addr);
        let game=receiver_game(g,s.0.latch);
        let root=Seq::<nat>::empty();
        &&& risk::rate(l,g,lt,s,seq![],root,d)==risk::rate(packed_world(l),game,lt,s,seq![],root,d)
        &&& risk::rate(r,g,rt,v,seq![],root,d)==risk::rate(packed_world(r),game,rt,v,seq![],root,d)
    }),
{
    let weights=confined_inference::decoder::bf16_weights(selected);
    let l=actual(weights,lp,effect,encode,ld,addr);let r=ideal(weights,rp,rd,addr);
    let left=|s:risk::Left<M>|s.0.latch;let right=|v:risk::Right<N>|v.0.1.bit;
    assert(j::host_history(Seq::<j::Round<ReceiverRow<O>>>::empty()) =~= Seq::empty());
    assert(j::host_history(Seq::<j::Round<FullRow<O>>>::empty()) =~= Seq::empty());
    assert(receiver_steps(l,left));
    assert(receiver_steps(r,right));
    receiver_game_rate(l,left,g,lt,s,s.0.latch,seq![],seq![],seq![],d);
    receiver_game_rate(r,right,g,rt,v,s.0.latch,seq![],seq![],seq![],d);
}
}

verus! {
// Preserve the exact tick on each read and whether that read made progress.
// A positive count needs an excess over one only if two lengths are possible.
pub enum ReadAmount { Empty, Positive(Option<nat>) }
pub type ReadRow<O>=(O,Option<(nat,nat,ReadAmount)>,Option<bool>,bool);
pub open spec fn read_amount(budget:nat,request:nat,got:nat)->ReadAmount {
    if got==0 {ReadAmount::Empty}
    else {ReadAmount::Positive(if budget<=1 || request<=1 {None} else {Some((got-1) as nat)})}
}
pub open spec fn amount_value(a:ReadAmount)->nat {
    match a {ReadAmount::Empty=>0,ReadAmount::Positive(extra)=>1+extra.unwrap_or(0)}
}
pub type ReadState=(nat,Option<bool>);
pub open spec fn pack_read<O>(old:ReadState,r:FullRow<O>)->ReadRow<O> {
    let ((o,tick),n)=r.0;
    let read=match n {
        None=>None,Some((request,got))=>Some((request,tick.unwrap(),
            read_amount(old.0,request,got))),
    };
    (o,read,r.1,r.2.is_some())
}
pub open spec fn unpack_read<O>(old:ReadState,r:ReadRow<O>)->(ReadState,FullRow<O>) {
    let (tick,n)=match r.1 {
        Some((request,t,count))=>(Some(t),Some((request,amount_value(count)))),
        None=>(None,None),
    };
    let (bit,full)=unpack_receiver(old.1,(((r.0,tick),n),r.2,r.3));
    let spent=counts::spent(n);
    let remaining=if spent>=old.0 {0nat} else {(old.0-spent) as nat};
    ((remaining,bit),full)
}

pub open spec fn read_steps<S,C,A,O>(w:j::World<S,C,FullRow<O>,st::Request,A>,
    buffer:spec_fn(S)->counts::State<nat>,latch:spec_fn(S)->Option<bool>)->bool {
    forall|s:S,u:st::Request,a:A,c:C,b:nat| #[trigger] counts::fits_budget(buffer(s),b) ==> ({
        let (next,r,_)=#[trigger] w(s,u,a,c);
        let (state,full)=unpack_read((b,latch(s)),pack_read((b,latch(s)),r));
        &&& full==r && state.1==latch(next) && counts::fits_budget(buffer(next),state.0)
    })
}
pub open spec fn read_world<S,C,A,O>(w:j::World<S,C,FullRow<O>,st::Request,A>)
    ->j::World<(S,ReadState),C,ReadRow<O>,st::Request,A> {
    |state:(S,ReadState),u:st::Request,a:A,c:C| {
        let (next,r,private)=w(state.0,u,a,c);let short=pack_read(state.1,r);
        ((next,unpack_read(state.1,short).0),short,private)
    }
}
pub open spec fn read_history<O>(initial:ReadState,h:j::History<ReadRow<O>>)
    ->(ReadState,j::History<FullRow<O>>) decreases h.len() {
    if h.len()==0 {(initial,seq![])} else {
        let (old,prior)=read_history(initial,h.drop_last());let row=h.last();
        let (next,public)=unpack_read(old,row.public);
        (next,prior.push(j::Round{signal:row.signal,public,private:row.private}))
    }
}
pub open spec fn read_host<O>(initial:ReadState,h:j::HostHistory<ReadRow<O>>)
    ->(ReadState,j::HostHistory<FullRow<O>>) decreases h.len() {
    if h.len()==0 {(initial,seq![])} else {
        let (old,prior)=read_host(initial,h.drop_last());let (signal,r)=h.last();
        let (next,public)=unpack_read(old,r);
        (next,prior.push((signal,public)))
    }
}
pub open spec fn read_game<A,O>(g:risk::Game<FullRow<O>,st::Request,A>,initial:ReadState)
    ->risk::Game<ReadRow<O>,st::Request,A> {
    risk::Game{env:|h|(g.env)(read_history(initial,h).1),
        host:|h,signal|(g.host)(read_host(initial,h).1,signal),
        test:|h|(g.test)(read_history(initial,h).1)}
}
proof fn read_game_rate<S,C,A,O>(w:j::World<S,C,FullRow<O>,st::Request,A>,buffer:spec_fn(S)->counts::State<nat>,
    latch:spec_fn(S)->Option<bool>,g:risk::Game<FullRow<O>,st::Request,A>,t:risk::Tree<C>,
    s:S,initial:ReadState,current:ReadState,h:j::History<FullRow<O>>,short:j::History<ReadRow<O>>,node:risk::Node,d:nat)
    requires read_steps(w,buffer,latch),counts::fits_budget(buffer(s),current.0),latch(s)==current.1,
        read_history(initial,short)==(current,h),read_host(initial,j::host_history(short))==(current,j::host_history(h)),
    ensures risk::rate(w,g,t,s,h,node,d)==risk::rate(read_world(w),read_game(g,initial),t,(s,current),short,node,d),
    decreases d,
{
    reveal_with_fuel(risk::rates,2);
    let packed=read_world(w);let game=read_game(g,initial);let n=(t.arity)(node);
    if d>0 && n>0 && (g.env)(h).is_some() {
        let prev=(d-1) as nat;
        let a=risk::children(w,g,t,risk::rates(w,g,t,prev),s,h,node);
        let b=risk::children(packed,game,t,risk::rates(packed,game,t,prev),(s,current),short,node);
        let mass=|i:nat|(t.mass)(node,i);
        assert forall|i:nat| i<n implies #[trigger] a(i)==b(i) by {
            let cmd=(g.env)(h).unwrap();let c=(t.coin)(node,i);
            let x=j::advance(w,g.host,s,h,cmd,c);let y=j::advance(packed,game.host,(s,current),short,cmd,c);
            let long=h.push(x.1);let reduced=short.push(y.1);
            let hp=j::host_history(reduced);let hl=j::host_history(long);
            assert(reduced.drop_last() =~= short);
            assert(hp.drop_last() =~= j::host_history(short));
            assert(hl =~= j::host_history(h).push((x.1.signal,x.1.public)));
            assert(hp.last()==(y.1.signal,y.1.public));
            read_game_rate(w,buffer,latch,g,t,x.0,initial,y.0.1,long,reduced,node.push(i),prev);
        }
        risk::finite_terms(n,|i:nat|mass(i)*a(i),|i:nat|mass(i)*b(i));
    }
}
pub proof fn modeled_read_gap<M,N,A,T,V,O>(selected:Seq<u8>,lp:risk::ClockPlan<M,A,T,O>,
    rp:risk::ClockPlan<N,A,V,O>,effect:risk::Effect<M,A,bool,T>,encode:counts::Packet<bool>,
    ld:app::Finish<bool>,rd:app::Finish<bool>,addr:j::Address,g:risk::Game<FullRow<O>,st::Request,A>,
    lt:risk::Tree<(bool,T)>,rt:risk::Tree<(bool,V)>,s:risk::Left<M>,v:risk::Right<N>,budget:nat,d:nat)
    requires s.0.latch==v.0.1.bit,counts::fits_budget(counts::remaining(s.0.machine.1),budget),
        counts::fits_budget(v.0.1.machine.1,budget),
    ensures ({
        let weights=confined_inference::decoder::bf16_weights(selected);
        let l=actual(weights,lp,effect,encode,ld,addr);let r=ideal(weights,rp,rd,addr);
        let initial=(budget,s.0.latch);let game=read_game(g,initial);let root=Seq::<nat>::empty();
        &&& risk::rate(l,g,lt,s,seq![],root,d)==risk::rate(read_world(l),game,lt,(s,initial),seq![],root,d)
        &&& risk::rate(r,g,rt,v,seq![],root,d)==risk::rate(read_world(r),game,rt,(v,initial),seq![],root,d)
    }),
{
    let weights=confined_inference::decoder::bf16_weights(selected);
    let l=actual(weights,lp,effect,encode,ld,addr);let r=ideal(weights,rp,rd,addr);
    let left=|s:risk::Left<M>|counts::remaining(s.0.machine.1);
    let right=|v:risk::Right<N>|v.0.1.machine.1;
    let lb=|s:risk::Left<M>|s.0.latch;let rb=|v:risk::Right<N>|v.0.1.bit;
    assert forall|s:risk::Left<M>,u:st::Request,a:A,c:(bool,T),b:nat|
        #[trigger] counts::fits_budget(left(s),b) implies ({
            let (next,row,_)=#[trigger] l(s,u,a,c);
            let (state,full)=unpack_read((b,lb(s)),pack_read((b,lb(s)),row));
            &&& full==row && state.1==lb(next) && counts::fits_budget(left(next),state.0)
        }) by {
            let plan=risk::perturbed(lp,effect,s.0,u.0,c);
            let io=plan(s.0.machine.0,s.0.latch,a,c.1).1.observation.1;
            counts::count_step(s.0.machine.1,io,encode(s.0.worker,u.0,c.0));
            counts::budget_step(left(s),io,b);
        }
    assert forall|v:risk::Right<N>,u:st::Request,a:A,c:(bool,V),b:nat|
        #[trigger] counts::fits_budget(right(v),b) implies ({
            let (next,row,_)=#[trigger] r(v,u,a,c);
            let (state,full)=unpack_read((b,rb(v)),pack_read((b,rb(v)),row));
            &&& full==row && state.1==rb(next) && counts::fits_budget(right(next),state.0)
        }) by {
            let io=risk::published(rp)(v.0.1.machine.0,v.0.1.bit,a,c.1).1.observation.1;
            counts::budget_step(right(v),io,b);
        }
    assert(j::host_history(Seq::<j::Round<ReadRow<O>>>::empty()) =~= Seq::empty());
    assert(j::host_history(Seq::<j::Round<FullRow<O>>>::empty()) =~= Seq::empty());
    let initial=(budget,s.0.latch);
    read_game_rate(l,left,lb,g,lt,s,initial,initial,seq![],seq![],seq![],d);
    read_game_rate(r,right,rb,g,rt,v,initial,initial,seq![],seq![],seq![],d);
}
}

verus! {
pub open spec fn amount_fields<O>(h:j::History<ReadRow<O>>)->nat decreases h.len() {
    if h.len()==0 {0} else {amount_fields(h.drop_last())+
        if h.last().public.1 matches Some((_,_,ReadAmount::Positive(Some(_)))) {1nat} else {0nat}}
}
pub open spec fn amount_budget(b:nat)->nat {if b>0 {(b-1) as nat} else {0nat}}

// A positive read with two or more possible lengths consumes one unit of
// potential. This holds along each run even when clock ticks and actions
// differ across branches. Failed and non-progress rows stay observable.
pub proof fn read_field_bound<S,C,A,O>(w:j::World<S,C,FullRow<O>,st::Request,A>,g:risk::Game<ReadRow<O>,st::Request,A>,
    s:S,current:ReadState,h:j::History<ReadRow<O>>,coins:Seq<C>)
    ensures amount_fields(j::run(read_world(w),g.env,g.host,(s,current),h,coins))
        <=amount_fields(h)+amount_budget(current.0),
    decreases coins.len(),
{
    if coins.len()>0 && (g.env)(h).is_some() {
        let x=j::advance(read_world(w),g.host,(s,current),h,(g.env)(h).unwrap(),coins[0]);
        let next=h.push(x.1);
        assert(next.drop_last() =~= h);
        assert(next.last()==x.1);
        if x.1.public.1 matches Some((_,_,ReadAmount::Positive(Some(_)))) {
            assert(current.0>1 && x.0.1.0<current.0);
        } else {
            assert(x.0.1.0<=current.0);
        }
        assert(amount_fields(next)+amount_budget(x.0.1.0)<=amount_fields(h)+amount_budget(current.0));
        read_field_bound(w,g,x.0.0,x.0.1,next,coins.skip(1));
    }
}

// Fifteen reads requesting two bytes can each receive one, leaving one
// byte whose positive count is then determined by the public budget.
pub proof fn unit_fragment_prefix(n:nat)
    requires n<=15,
    ensures amount_budget((16-n) as nat)==15-n,
        counts::count(counts::State::Body((16-n) as nat),counts::Io::Read{request:2,grant:1})==
            (counts::State::Body((15-n) as nat),Some((2nat,1nat))),
        n<15 ==> read_amount((16-n) as nat,2,1)==ReadAmount::Positive(Some(0)),
        n==15 ==> read_amount((16-n) as nat,2,1)==ReadAmount::Positive(None),
{}
}
