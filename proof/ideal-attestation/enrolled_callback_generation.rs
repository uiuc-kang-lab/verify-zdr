// The stopping index is measured in attempts. An absent entry is a distinct stop.
verus! {
#[verifier::opaque]
pub open spec fn first_stop(plan:Seq<bool>,i:nat,end:nat)->Option<nat>
    decreases end as int-i,
{
    if i>=end {None}
    else if at(plan,i)!=Some(false){Some(i)}
    else{first_stop(plan,i+1,end)}
}
pub open spec fn cut(plan:Seq<bool>,i:nat,natural:Decision)->Decision {
    match first_stop(plan,i,natural.1){None=>natural,Some(k)=>stopped(plan,k)}
}

pub proof fn first_stop_bounds(plan:Seq<bool>,i:nat,end:nat)
    ensures match first_stop(plan,i,end){
        Some(k)=>i<=k<end && at(plan,k)!=Some(false)
            && forall|j:nat| i<=j<k ==> #[trigger] at(plan,j)==Some(false),
        None=>forall|j:nat| i<=j<end ==> #[trigger] at(plan,j)==Some(false),
    },
    decreases end as int-i,
{
    reveal(first_stop);
    if i<end && at(plan,i)==Some(false){first_stop_bounds(plan,i+1,end);}
}

pub proof fn cut_emit(w:Seq<f32>,q:Seq<u32>,limit:int,m:usize,p:Seq<bool>,i:nat,g:nat)
    requires g<=m,i+2*(m as int-g)<=all_continue(limit,m).len(),
    ensures ({
        let b=emit(w,q,limit,m,all_continue(limit,m),i,g);
        &&& b.0!=Verdict::Unavailable && b.0!=Verdict::Cancelled
        &&& b.1>=i && emit(w,q,limit,m,p,i,g)==cut(p,i,b)
    }),
    decreases m as int-g,
{
    reveal(emit);reveal(first_stop);
    let blank=all_continue(limit,m);
    if g<m {
        assert(at(blank,i)==Some(false));
        assert(at(blank,i+1)==Some(false));
        let scores=replay(w,q+sequence(w,q,g)).logits;
        if finite_scores(scores) && !eos(choice(scores) as u32) && g+1!=m && q.len()+g+1!=limit {
            cut_emit(w,q,limit,m,p,i+2,g+1);
            let rest=emit(w,q,limit,m,blank,i+2,g+1);
            assert(rest.1>=i+2);
            if at(p,i)==Some(false) && at(p,i+1)==Some(false){
                assert(first_stop(p,i,rest.1)==first_stop(p,i+1,rest.1));
                assert(first_stop(p,i+1,rest.1)==first_stop(p,i+2,rest.1));
            }
        }
    }
}

pub proof fn cut_prefill(w:Seq<f32>,q:Seq<u32>,limit:int,m:usize,p:Seq<bool>,i:nat,k:nat)
    requires k<=q.len(),i+q.len()-k+2*(m as nat)<=all_continue(limit,m).len(),
    ensures ({
        let b=prefill(w,q,limit,m,all_continue(limit,m),i,k);
        &&& b.0!=Verdict::Unavailable && b.0!=Verdict::Cancelled
        &&& b.1>=i && prefill(w,q,limit,m,p,i,k)==cut(p,i,b)
    }),
    decreases q.len() as int-k,
{
    reveal(prefill);reveal(first_stop);
    if k>=q.len(){cut_emit(w,q,limit,m,p,i,0);}
    else{
        assert(at(all_continue(limit,m),i)==Some(false));
        cut_prefill(w,q,limit,m,p,i+1,k+1);
    }
}

pub proof fn cut_generation(w:Seq<f32>,q:Seq<u32>,limit:int,out:nat,logits:nat,m:usize,p:Seq<bool>)
    ensures ({let b=generation_decision(w,q,limit,out,logits,m,all_continue(limit,m),0);b.0!=Verdict::Unavailable && b.0!=Verdict::Cancelled}),
        generation_decision(w,q,limit,out,logits,m,p,0)
        ==cut(p,0,generation_decision(w,q,limit,out,logits,m,all_continue(limit,m),0)),
{
    reveal(first_stop);
    if good_inputs(q,limit,out,logits,m) && m>0 && q.len()<limit {
        cut_prefill(w,q,limit,m,p,1,0);
    }
}
}

verus! {
pub open spec fn stopped_prefix(n:nat,seen:Seq<bool>)->bool{
    if clear_polls(seen){seen.len()==n}else{0<seen.len()<=n && seen.last() && clear_polls(seen.drop_last())}
}
}
