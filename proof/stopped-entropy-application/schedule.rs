use vstd::prelude::*;
use crate::{accounting as risk,pool,portable::{Word,Observation}};
verus! {
pub enum Output { Source(risk::Seed), Key(nat) }
pub enum Native { Collection(Seq<pool::Event>,bool), Generation(nat) }
pub struct Slot {pub at:nat,pub zero:Output,pub one:Output}
pub type Program=Seq<Slot>;
// hist contains completed rounds; an uncovered unfinished turn is never advanced here.
pub struct End<V>{pub start:Seq<V>,pub hist:Word,pub complete:bool,pub returns:Seq<Option<Output>>}
pub open spec fn observation<V>(e:End<V>)->Observation<V>{
    (e.start,if e.complete{Some(e.hist)}else{None})
}
pub open spec fn select_output(slot:Slot,h:Word)->Output{
    if slot.at>0 && slot.at<=h.len() && h[slot.at as int-1].0==seq![1u8]{slot.one}else{slot.zero}
}
// Run the same public program independently on every final endpoint, also
// beyond the other endpoint's stop or first discrepancy.
pub open spec fn simulate(p:Program,h:Word)->Seq<Option<Output>>{
    Seq::new(p.len(),|i:int|if p[i].at<h.len(){Some(select_output(p[i],h))}else{None})
}
pub proof fn causal(s:Slot,h:Word,k:Word)
    requires s.at<=h.len(),s.at<=k.len(),h.take(s.at as int)==k.take(s.at as int),
    ensures select_output(s,h)==select_output(s,k),
{if s.at>0{let i=s.at as int-1;assert(h.take(s.at as int)[i]==h[i]);assert(k.take(s.at as int)[i]==k[i]);}}
pub open spec fn usable(o:Output)->bool{
    match o {Output::Key(i)=>i<crate::quotient::alphabet(),_=>true}
}
pub open spec fn same_type(a:Output,b:Output)->bool{
    match (a,b){(Output::Key(_),Output::Key(_))|(Output::Source(_),Output::Source(_))=>true,_=>false}
}
pub open spec fn ready(p:Program)->bool{
    forall|i:int|0<=i<p.len() ==> {
        let s=#[trigger] p[i];usable(s.zero) && usable(s.one) && same_type(s.zero,s.one)
        && (i>0 ==> p[i-1].at<=s.at)
    }
}
pub open spec fn read(e:Native)->Output{
    match e {Native::Collection(h,r)=>Output::Source(risk::seed(h,r)),Native::Generation(i)=>Output::Key(i)}
}
pub open spec fn lawful(e:Native)->bool{
    match e {Native::Collection(h,r)=>pool::legal(pool::start(),h) && (r ==> !pool::ended(pool::start(),h).active),
        Native::Generation(i)=>i<crate::quotient::alphabet()}
}
pub open spec fn tape(p:Program,h:Word,input:Seq<Option<Native>>)->bool{
    &&& p.len()==input.len()
    &&& forall|i:int|0<=i<p.len() ==> {
        let s=#[trigger] p[i];let x=input[i];x.is_some()==(s.at<h.len())
            && (x.is_some() ==> lawful(x.unwrap()) && same_type(read(x.unwrap()),s.zero))
    }
}
pub open spec fn meet<V>(l:End<V>,r:End<V>,at:nat)->bool{
    l.start==r.start && at<l.hist.len() && at<r.hist.len() && l.hist.take(at as int)==r.hist.take(at as int)
}
pub open spec fn pair(a:Output,b:Output)->risk::Pair{
    match (a,b) {
        (Output::Source(l),Output::Source(r))=>risk::Pair::SeedPair{left:l,right:r},
        (Output::Key(l),Output::Key(r))=>risk::Pair::Generation{left:l,right:r},
        _=>risk::Pair::Other{left:0,right:0},
    }
}
pub open spec fn events<V>(p:Program,l:End<V>,r:End<V>,input:Seq<Option<Native>>,n:nat)->Seq<risk::Pair>
    decreases n,
{
    if n==0 {Seq::empty()}else{
        let i=n as int-1;let prior=events(p,l,r,input,(n-1) as nat);let s=p[i];
        if meet(l,r,s.at){prior.push(pair(read(input[i].unwrap()),select_output(s,r.hist)))}else{prior}
    }
}
pub proof fn co_registered<V>(plan:Program,x:End<V>,y:End<V>,input:Seq<Option<Native>>,i:int)
    requires 0<=i<plan.len(),tape(plan,x.hist,input),y.returns==simulate(plan,y.hist),
    ensures ({
        let slot=plan[i];let before=events(plan,x,y,input,i as nat);let after=events(plan,x,y,input,(i+1) as nat);
        &&& y.returns[i].is_some()==(slot.at<y.hist.len())
        &&& if meet(x,y,slot.at){
            input[i].is_some() && y.returns[i].is_some() && after==before.push(pair(read(input[i].unwrap()),y.returns[i].unwrap()))
        }else{after==before}
    }),
{}
pub proof fn within<V>(p:Program,l:End<V>,r:End<V>,input:Seq<Option<Native>>,n:nat)
    requires ready(p),tape(p,l.hist,input),n<=p.len(),
    ensures risk::admitted(events(p,l,r,input,n)),decreases n,
{
    if n>0{
        let i=n as int-1;let s=p[i];let prev=events(p,l,r,input,(n-1) as nat);
        within(p,l,r,input,(n-1) as nat);
        if meet(l,r,s.at){
            let x=input[i].unwrap();let a=read(x);let b=select_output(s,r.hist);let e=pair(a,b);
            if let Native::Collection(h,rt)=x {risk::selected_pool(h,rt);}
            assert(prev.push(e).drop_last() =~= prev);
        }
    }
}
// A stopped capture discloses no future slots, even when the simulator has them.
pub proof fn future_ignored<V>(p:Program,l:End<V>,r:End<V>,a:Seq<Option<Native>>,b:Seq<Option<Native>>,n:nat)
    requires n<=p.len(),forall|i:int|0<=i<n && meet(l,r,(#[trigger]p[i]).at) ==> a[i]==b[i],
    ensures events(p,l,r,a,n)==events(p,l,r,b,n),decreases n,
{if n>0{future_ignored(p,l,r,a,b,(n-1) as nat);}}
pub open spec fn tag(e:pool::Event)->(nat,nat){
    match e{pool::Event::Positive(b)=>(0,b.len()),pool::Event::Retry=>(1,0),pool::Event::Error=>(2,0),
        pool::Event::Unavailable=>(3,0),pool::Event::Refused=>(4,0)}
}
pub open spec fn shape(s:pool::State)->(int,int,nat,bool){(s.lane,s.remaining_calls,s.bytes.len(),s.active)}
pub proof fn one_return(a:pool::State,b:pool::State,x:pool::Event,y:pool::Event)
    requires shape(a)==shape(b),tag(x)==tag(y),
    ensures pool::permitted(a,x)==pool::permitted(b,y),shape(pool::update(a,x))==shape(pool::update(b,y)),
{match (x,y){(pool::Event::Positive(u),pool::Event::Positive(v))=>{},_=>{}}}
pub proof fn lengths(a:Seq<pool::Event>,b:Seq<pool::Event>,returned:bool)
    requires a.len()==b.len(),forall|i:int|0<=i<a.len() ==> tag(#[trigger] a[i])==tag(#[trigger] b[i]),
    ensures pool::legal(pool::start(),a)==pool::legal(pool::start(),b),
        shape(pool::ended(pool::start(),a))==shape(pool::ended(pool::start(),b)),risk::seed(a,returned)==risk::seed(b,returned),
    decreases a.len(),
{
    if a.len()>0{
        let aa=a.drop_last();let bb=b.drop_last();let i=a.len()-1;
        assert forall|j:int|0<=j<aa.len() implies tag(#[trigger] aa[j])==tag(#[trigger] bb[j]) by {assert(aa[j]==a[j] && bb[j]==b[j]);}
        lengths(aa,bb,returned);assert(a.last()==a[i] && b.last()==b[i]);
        one_return(pool::ended(pool::start(),aa),pool::ended(pool::start(),bb),a.last(),b.last());
    }
}
}
