// Denotation of the real generator's checks, poll order, and token selection.
verus! {
pub enum Verdict { Rejected, Cancelled, Unavailable, Complete(nat) }
pub type Decision = (Verdict,nat); // absolute index of next poll
pub open spec fn at(plan:Seq<bool>,i:nat)->Option<bool>{
    if i<plan.len(){Some(plan[i as int])}else{None}
}
pub open spec fn stopped(plan:Seq<bool>,i:nat)->Decision{
    (if i<plan.len(){Verdict::Cancelled}else{Verdict::Unavailable},i+1)
}
pub open spec fn finite_scores(v:Seq<f32>)->bool{
    forall|j:int| 0<=j<v.len() ==> ((#[trigger] v[j]).to_bits_spec() & 0x7fff_ffffu32)<0x7f80_0000u32
}
pub open spec fn good_inputs(prompt:Seq<u32>,limit:int,out:nat,logits:nat,maximum:usize)->bool{
    &&& 0<prompt.len()<=limit
    &&& forall|j:int| 0<=j<prompt.len() ==> #[trigger] prompt[j]<VOCAB
    &&& maximum<=out && logits==VOCAB
}

#[verifier::opaque]
pub open spec fn emit(weights:Seq<f32>,prompt:Seq<u32>,limit:int,maximum:usize,
    plan:Seq<bool>,i:nat,g:nat)->Decision
    decreases maximum as int-g,
{
    if g>=maximum {(Verdict::Complete(g),i)}
    else if at(plan,i)!=Some(false){stopped(plan,i)}
    else {
        let scores=replay(weights,prompt+sequence(weights,prompt,g)).logits;
        if !finite_scores(scores){(Verdict::Rejected,i+1)}
        else if eos(choice(scores) as u32) || g+1==maximum || prompt.len()+g+1==limit {
            (Verdict::Complete(g+1),i+1)
        } else if at(plan,i+1)!=Some(false){stopped(plan,i+1)}
        else {emit(weights,prompt,limit,maximum,plan,i+2,g+1)}
    }
}

#[verifier::opaque]
pub open spec fn prefill(weights:Seq<f32>,prompt:Seq<u32>,limit:int,maximum:usize,
    plan:Seq<bool>,i:nat,p:nat)->Decision
    decreases prompt.len() as int-p,
{
    if p>=prompt.len(){emit(weights,prompt,limit,maximum,plan,i,0)}
    else if at(plan,i)!=Some(false){stopped(plan,i)}
    else {prefill(weights,prompt,limit,maximum,plan,i+1,p+1)}
}

pub open spec fn generation_decision(weights:Seq<f32>,prompt:Seq<u32>,limit:int,out:nat,logits:nat,
    maximum:usize,plan:Seq<bool>,i:nat)->Decision{
    if !good_inputs(prompt,limit,out,logits,maximum){(Verdict::Rejected,i)}
    else if at(plan,i)!=Some(false){stopped(plan,i)}
    else if maximum==0 || prompt.len()==limit {(Verdict::Complete(0),i+1)}
    else {prefill(weights,prompt,limit,maximum,plan,i+1,0)}
}
pub open spec fn generated_result(r:Result<Completion,GenerationError>,phase:Phase)->Verdict{
    match r {Err(_)=>Verdict::Rejected,Ok(c)=>
        if c.stop_reason==StopReason::Cancelled {
            if phase==Phase::Missing{Verdict::Unavailable}else{Verdict::Cancelled}
        }else{Verdict::Complete(c.generated as nat)}}
}
pub proof fn actual_poll<S:NextPoll>(old:Polls<S>,new:Polls<S>,stop:bool)
    requires old.valid(),new.follows(old),new.issued()==old.issued().push(new.seen().last()),
        new.seen()==old.seen().push(new.seen().last()),old.state()==Phase::Active,
        stop==(new.state()!=Phase::Active), stop==(new.seen().last()!=Some(false)),
    ensures old.plan().is_some() ==> {
        let i=old.issued().len();let x=at(old.plan().unwrap(),i);
        &&& stop==(x!=Some(false))
        &&& new.state()==match x{None=>Phase::Missing,Some(true)=>Phase::Cancelled,Some(false)=>Phase::Active}
    }
{
    new.describe();
    let i=old.issued().len();
    assert(new.issued()[i as int]==new.seen().last());
    assert(authorized_at(new.plan(),i,new.issued()[i as int]));
}
}
