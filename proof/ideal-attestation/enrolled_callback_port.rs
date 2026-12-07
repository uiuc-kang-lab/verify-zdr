// An owner issues two independent, forward-only readers of one enrollment.
extern crate alloc;
use self::alloc::vec::Vec;
use vstd::prelude::*;
use confined_inference::scheduled_external_polls::{NextPoll,Tape,Polls,Phase};
use confined_inference::{generation_verified as gv,text};
use confined_boundary::Completion;
use crate::{actual_status,predicted,ordinary_status,CONTEXT,records};

verus! {
pub type Profile=((usize,usize),Seq<u8>,Seq<bool>);
pub struct Enrollment {address:(usize,usize),id:[u8;8],word:Vec<bool>}
pub enum Callback<F:FnMut()->bool>{Ordinary(F),Enrolled(Enrollment)}
impl<F:FnMut()->bool> Callback<F>{
    pub open spec fn enrollment(&self)->Option<Profile>{
        match self {Self::Ordinary(_)=>None,Self::Enrolled(e)=>Some(e.profile())}
    }
}
impl Enrollment{
    pub closed spec fn profile(&self)->Profile{(self.address,self.id@,self.word@)}
    pub fn new(address:(usize,usize),id:[u8;8],word:Vec<bool>)->(e:Self)
        ensures e.profile()==(address,id@,word@),
    {Self{address,id,word}}
    pub fn issue<F:FnMut()->bool>(&self)->(p:Callback<F>)
        ensures p.enrollment()==Some(self.profile()),
    {
        let mut word=Vec::new();word.extend_from_slice(&self.word);
        Callback::Enrolled(Self{address:self.address,id:self.id,word})
    }
    pub fn pair<F:FnMut()->bool,G:FnMut()->bool>(&self)->(p:(Callback<F>,Callback<G>))
        ensures p.0.enrollment()==Some(self.profile()),p.1.enrollment()==p.0.enrollment(),
    {(self.issue(),self.issue())}
    pub fn open(&self)->(s:Tape<'_>)
        ensures s.ready(),s.plan()==Some(self.profile().2),s.events().len()==0,
    {Tape::new(&self.word)}
}

pub open spec fn raw(p:Seq<bool>,n:nat)->Seq<Option<bool>>{Seq::new(n,|i:int|gv::at(p,i as nat))}
pub open spec fn booleans(r:Seq<Option<bool>>)->Seq<bool>{Seq::new(r.len(),|i:int|r[i]!=Some(false))}
pub open spec fn ordinary(d:gv::Verdict)->gv::Verdict{if d==gv::Verdict::Unavailable{gv::Verdict::Cancelled}else{d}}
pub open spec fn baseline(w:Seq<f32>,s:text::Shape,b:Seq<u8>,out:nat)->gv::Decision {
    predicted(w,s,b,out,gv::all_continue(CONTEXT as int,records::token_count(b) as usize),0)
}
pub open spec fn governed(w:Seq<f32>,s:text::Shape,b:Seq<u8>,out:nat,profile:Option<Profile>,seen:Seq<bool>,c:Completion)->bool {
    &&& gv::stopped_prefix(baseline(w,s,b,out).1,seen)
    &&& profile matches Some((_,_,p)) ==> {
        let free=baseline(w,s,b,out);let d=gv::cut(p,0,free);
        &&& predicted(w,s,b,out,p,0)==d
        &&& seen==booleans(raw(p,d.1))
        &&& actual_status(c)==ordinary(d.0)
    }
}
pub proof fn cut_producer(w:Seq<f32>,s:text::Shape,b:Seq<u8>,out:nat,p:Seq<bool>)
    ensures baseline(w,s,b,out).0!=gv::Verdict::Unavailable,baseline(w,s,b,out).0!=gv::Verdict::Cancelled,
        predicted(w,s,b,out,p,0)==gv::cut(p,0,baseline(w,s,b,out)),
{
    reveal(gv::first_stop);
    if records::inference_request_valid(b,crate::MAX_INPUT,crate::MAX_NEW_TOKENS as u32)
        && vstd::utf8::valid_utf8(b.skip(8)) {
        text::cut_text(w,None,b.skip(8),s,CONTEXT as int,crate::limits(),records::token_count(b) as usize,out,p);
    }
}
pub proof fn describe<S:NextPoll>(q:&Polls<S>,p:Seq<bool>)
    requires q.valid(),q.start().len()==0,q.plan()==Some(p),
    ensures q.seen()==raw(p,q.issued().len()),
        gv::clear_polls(booleans(q.seen()))==(q.state()==Phase::Active),
        q.state()==Phase::Missing ==> q.seen().len()>p.len() && q.seen().last().is_none(),
        q.state()==Phase::Cancelled ==> q.seen().len()>0 && q.seen().last()==Some(true),
{
    q.describe();
    assert(q.seen() =~= q.issued());
    assert forall|i:int| 0<=i<q.seen().len() implies #[trigger] q.seen()[i]==gv::at(p,i as nat) by {
        assert(confined_inference::scheduled_external_polls::authorized_at(Some(p),i as nat,q.issued()[i]));
    }
    assert(q.seen() =~= raw(p,q.issued().len()));
    if q.state()==Phase::Active{
        assert forall|i:int| 0<=i<q.seen().len() implies !(#[trigger] booleans(q.seen())[i]) by {assert(q.seen()[i]==Some(false));}
    }else{
        let i=q.seen().len() as int-1;
        assert(q.seen()[i]!=Some(false));
        assert(booleans(q.seen())[i]);
    }
}
pub proof fn relation(p:Seq<bool>,base:gv::Decision)
    ensures ({
        let d=gv::cut(p,0,base);let observations=booleans(raw(p,d.1));
        &&& gv::stopped_prefix(base.1,observations)
        &&& gv::clear_polls(observations)==gv::first_stop(p,0,base.1).is_none()
        &&& gv::first_stop(p,0,base.1) matches Some(k) ==> observations.len()==k+1 && observations.last()
            && (if k<p.len(){d.0==gv::Verdict::Cancelled}else{k==p.len() && d.0==gv::Verdict::Unavailable})
        &&& gv::first_stop(p,0,base.1).is_none() ==> d==base
    }),
{
    gv::first_stop_bounds(p,0,base.1);
    let d=gv::cut(p,0,base);let seen=booleans(raw(p,d.1));
    match gv::first_stop(p,0,base.1){
        None=>{assert forall|i:int| 0<=i<seen.len() implies !(#[trigger] seen[i]) by {assert(gv::at(p,i as nat)==Some(false));}},
        Some(k)=>{
            assert(seen[k as int]);
            if k>p.len(){assert(gv::at(p,p.len())==Some(false));}
            assert forall|i:int| 0<=i<seen.drop_last().len() implies !(#[trigger] seen.drop_last()[i]) by {
                assert(gv::at(p,i as nat)==Some(false));
                assert(seen.drop_last()[i]==seen[i]);
            }
        },
    }
}
}

verus! {
// Check only the authorization for each poll that this invocation actually reached.
pub open spec fn locally_authorized(p:Seq<bool>,seen:Seq<bool>)->bool{
    forall|i:int| 0<=i<seen.len() ==> #[trigger] seen[i]==(gv::at(p,i as nat)!=Some(false))
}

pub proof fn unique(p:Seq<bool>,base:gv::Decision,seen:Seq<bool>)
    requires gv::stopped_prefix(base.1,seen),locally_authorized(p,seen),
    ensures seen==booleans(raw(p,gv::cut(p,0,base).1)),
{
    gv::first_stop_bounds(p,0,base.1);
    let d=gv::cut(p,0,base);
    match gv::first_stop(p,0,base.1){
        None=>{
            if !gv::clear_polls(seen){
                let last=seen.len() as int-1;
                assert(seen[last]);
                assert(gv::at(p,last as nat)==Some(false));
            }
        },
        Some(k)=>{
            if seen.len()<=k{
                if !gv::clear_polls(seen){
                    let last=seen.len() as int-1;
                    assert(seen[last]);assert(gv::at(p,last as nat)==Some(false));
                }
            }
            assert(seen[k as int]);
            if gv::clear_polls(seen){assert(!seen[k as int]);}
            if k+1<seen.len(){assert(seen.drop_last()[k as int]==seen[k as int]);}
        },
    }
    assert(seen.len()==d.1);
    assert forall|i:int| 0<=i<seen.len() implies #[trigger] seen[i]==booleans(raw(p,d.1))[i] by {}
    assert(seen =~= booleans(raw(p,d.1)));
}
}

verus! {
pub type Policy=spec_fn(Seq<bool>)->Option<bool>;
pub open spec fn follows_policy(rule:Policy,s:Seq<bool>)->bool{
    forall|i:int| 0<=i<s.len() ==> #[trigger] s[i]==(rule(s.take(i))!=Some(false))
}
pub proof fn causal_prefix(n:nat,s:Seq<bool>,i:int)
    requires gv::stopped_prefix(n,s),0<=i<s.len(),
    ensures s.take(i)==Seq::new(i as nat,|_:int|false),
{
    assert forall|j:int| 0<=j<i implies !#[trigger] s[j] by {
        if !gv::clear_polls(s){assert(s.drop_last()[j]==s[j]);}
    }
    assert(s.take(i) =~= Seq::new(i as nat,|_:int|false));
}
pub proof fn adaptive(n:nat,rule:Policy,a:Seq<bool>,b:Seq<bool>)
    requires gv::stopped_prefix(n,a),gv::stopped_prefix(n,b),follows_policy(rule,a),follows_policy(rule,b),
    ensures a==b,
{
    assert forall|i:int| 0<=i<a.len() && i<b.len() implies #[trigger] a[i]==#[trigger] b[i] by {
        causal_prefix(n,a,i);causal_prefix(n,b,i);
        assert(a[i]==(rule(a.take(i))!=Some(false)));
        assert(b[i]==(rule(b.take(i))!=Some(false)));
    }
    if a.len()<b.len(){
        assert(!gv::clear_polls(a));
        let j=a.len() as int-1;assert(a[j]);assert(b[j]==a[j]);
        if !gv::clear_polls(b){assert(b.drop_last()[j]==b[j]);}
    }
    if b.len()<a.len(){
        assert(!gv::clear_polls(b));
        let j=b.len() as int-1;assert(b[j]);assert(a[j]==b[j]);
        if !gv::clear_polls(a){assert(a.drop_last()[j]==a[j]);}
    }
    assert(a =~= b);
}
}

use confined_boundary::{composition::{self,Handler},Gate};
use self::alloc::vec;
verus! {
pub open spec fn sufficient(p:Seq<bool>,natural_count:nat)->bool {
    natural_count<=p.len() || !gv::clear_polls(p)
}
pub proof fn supply(p:Seq<bool>,base:gv::Decision)
    requires base.0!=gv::Verdict::Unavailable,
    ensures ({
        let d=gv::cut(p,0,base);
        &&& sufficient(p,base.1)==(d.1<=p.len())
        &&& (d.0==gv::Verdict::Unavailable)==(!sufficient(p,base.1))
        &&& sufficient(p,base.1) ==> forall|i:nat| i<d.1 ==> (#[trigger] gv::at(p,i)).is_some()
        &&& !sufficient(p,base.1) ==> d.1==p.len()+1 && gv::first_stop(p,0,base.1)==Some(p.len())
    }),
{
    gv::first_stop_bounds(p,0,base.1);relation(p,base);
    match gv::first_stop(p,0,base.1){
        None=>{if p.len()<base.1 {assert(gv::at(p,p.len())==Some(false));}},
        Some(k)=>{
            if k<p.len(){assert(p[k as int]);}
            else{assert(k==p.len());
                assert forall|i:int| 0<=i<p.len() implies !(#[trigger] p[i]) by {
                    assert(gv::at(p,i as nat)==Some(false));
                }
            }
        },
    }
}

// The caller supplies a gate already opened by its authenticated request path.
// This function owns the scratch and withholds the record before calling the encoder.
pub fn guarded_record<F:FnMut()->bool>(p:&mut crate::Producer<F>,gate:&mut Gate,request:&[u8],capacity:usize)
    ->(record:Option<Vec<u8>>)
    requires old(p).ready(),old(gate).valid(),old(gate).running(),records::request_valid(request@,61440),capacity<=61440,
        old(p).enrollment() matches Some((_,id,_)) && id==request@.subrange(1,9),
    ensures final(p).ready(),final(gate).valid(),final(gate).terminal(),({
        let w=old(p).enrollment().unwrap().2;let b=request@.skip(9);let n=baseline(old(p).weights(),old(p).shape(),b,capacity as nat);
        let d=gv::cut(w,0,n);let last=final(p).calls().last();
        &&& final(p).calls()==old(p).calls().push(last) && last.0==b && last.1.len()==capacity
        &&& record.is_some()==sufficient(w,n.1) && final(p).missing()==record.is_none()
        &&& record.is_none() ==> d.0==gv::Verdict::Unavailable && final(gate).releases()==old(gate).releases()
        &&& record matches Some(r) ==> d.0!=gv::Verdict::Unavailable && composition::response_for(request@,last.1,last.2,r@,capacity)
    }),
{
    let ghost initial=*p;let ghost w=p.enrollment().unwrap().2;let ghost b=request@.skip(9);
    let mut output=vec![0u8;capacity];
    let body=&request[9..];assert(body@ =~= b);
    let c=p.invoke(body,output.as_mut_slice());
    let ghost bytes=output@;let ghost base=baseline(initial.weights(),initial.shape(),b,capacity as nat);
    proof{cut_producer(initial.weights(),initial.shape(),b,capacity as nat,w);supply(w,base);
        assert(initial.measured(b,bytes,c,p.decisions()));
        assert(p.calls().last()==(b,bytes,c));
        assert(bytes.len()==capacity);
        assert(p.missing()==(!sufficient(w,base.1)));
    }
    if p.exhausted(){gate.fail();return None;}
    let mut buffer=vec![0u8;10];buffer.extend_from_slice(&output);
    assert(buffer@.skip(10) =~= bytes);
    let n=composition::encode_response(gate,buffer.as_mut_slice(),request,c);
    let mut limited=Vec::new();limited.extend_from_slice(&buffer[..n]);
    assert(limited@ =~= buffer@.subrange(0,n as int));
    assert(composition::response_for(request@,bytes,c,limited@,capacity));
    Some(limited)
}
}
