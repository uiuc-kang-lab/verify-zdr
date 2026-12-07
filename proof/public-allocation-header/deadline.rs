use vstd::prelude::*;
use crate::{stopped_cuts as cuts,stopped_reading as observer,stopped_tester as tester};
verus! {
pub type Bytes=Seq<u8>;
pub struct Seen {pub wire:Bytes,pub end:Option<usize>}
pub open spec fn reading(s:Seen,k:int)->observer::Reading {tester::at_cut(s.wire,s.end,k)}
pub struct Arm<H>{pub prefix:H,pub x:u8,pub y:u8,pub real:Seen,pub ideal:Seen}
pub struct Pair<H,C>{pub weight:nat,pub left:Arm<H>,pub right:Arm<H>,pub coins:C}
pub type Rule<H,C>=spec_fn(H,C)->Option<Bytes>;
// H must encode the complete information available before irrevocably offering
// this piece, including all allowed V1 observations and previous randomness.
pub open spec fn covered<H,C>(p:Pair<H,C>,k:int,f:Rule<H,C>)->bool{
    &&& p.left.prefix==p.right.prefix
    &&& reading(p.left.ideal,k).early==f(p.left.prefix,p.coins)
    &&& reading(p.right.ideal,k).early==f(p.right.prefix,p.coins)
    &&& cuts::header(cuts::third(p.left.x,p.left.y)).take(k)!=cuts::header(cuts::third(p.right.x,p.right.y)).take(k)
}
/// This is the simulator's information in one actual V1 activation. An
/// explicitly sent environment signal may depend on earlier private replies.
pub struct Before<M,P,L>{pub state:M,pub past:crate::joint::HostHistory<P>,pub signal:Bytes,pub release:L}
pub open spec fn prediction<M,P,L,A,D,T>(host:crate::joint::Host<P,A>,
    propose:crate::joint::Propose<M,A,T,D>,publish:crate::joint::Publish<M,A,D,L,T,P>,
    latch:spec_fn(crate::joint::HostHistory<P>,Bytes,P)->Option<Bytes>)->Rule<Before<M,P,L>,T>{
    |b:Before<M,P,L>,t:T| {
        let a=host(b.past,b.signal);
        latch(b.past,b.signal,publish(b.state,a,propose(b.state,a,t),b.release,t).1)
    }
}
/// The latched observation at an actual ideal-world activation factors through
/// the above public inputs, even if the two environments' private histories,
/// commands, functionality states and honest coins differ.
pub proof fn at_activation<M,P,L,A,D,T,F,U,K>(host:crate::joint::Host<P,A>,
    propose:crate::joint::Propose<M,A,T,D>,func:crate::joint::Functionality<F,U,A,D,K,L>,
    publish:crate::joint::Publish<M,A,D,L,T,P>,latch:spec_fn(crate::joint::HostHistory<P>,Bytes,P)->Option<Bytes>,
    h:crate::joint::History<P>,state:(F,M),cmd:(U,Bytes),coins:(K,T))
    ensures ({
        let past=crate::joint::host_history(h);
        let a=host(past,cmd.1);
        let release=func(state.0,cmd.0,a,propose(state.1,a,coins.1),coins.0).1;
        let b=Before{state:state.1,past:past,signal:cmd.1,release:release};
        let step=crate::joint::advance(crate::joint::ideal(propose,func,publish),host,state,h,cmd,coins);
        prediction(host,propose,publish,latch)(b,coins.1)==latch(past,cmd.1,step.1.public)
    }),
{}
pub open spec fn votes<H>(a:Arm<H>,k:int,ideal:bool)->nat{
    let s=if ideal{a.ideal}else{a.real};
    if observer::vote(a.x,a.y,k,reading(s,k)){1}else{0}
}
pub struct Totals{pub mass:nat,pub overlap:nat,pub real:nat,pub ideal:nat,pub real_misses:nat}
pub open spec fn totals<H,C>(ps:Seq<Pair<H,C>>,k:int,f:Rule<H,C>)->Totals decreases ps.len(){
    if ps.len()==0 {Totals{mass:0,overlap:0,real:0,ideal:0,real_misses:0}} else {
        let t=totals(ps.drop_last(),k,f);let p=ps.last();let w=p.weight;
        let r=votes(p.left,k,false)+votes(p.right,k,false);
        let i=votes(p.left,k,true)+votes(p.right,k,true);
        Totals{mass:t.mass+w,overlap:t.overlap+if covered(p,k,f){w}else{0nat},
            real:t.real+w*r,ideal:t.ideal+w*i,real_misses:t.real_misses+w*((2-r) as nat)}
    }
}
/// Numerators have denominator twice the total pair weight. Real failures are
/// charged from those same runs. Different histories carry no overlap credit.
pub proof fn conditional_gap<H,C>(ps:Seq<Pair<H,C>>,k:int,f:Rule<H,C>)
    requires 0<=k<=4,
    ensures ({
        let t=totals(ps,k,f);
        &&& t.real+t.real_misses==2*t.mass
        &&& t.ideal+t.overlap<=2*t.mass
        &&& t.real+t.real_misses>=t.ideal+t.overlap
    }),
    decreases ps.len(),
{
    if ps.len()>0 {
        conditional_gap(ps.drop_last(),k,f);
        let p=ps.last();let w=p.weight;
        let r=votes(p.left,k,false)+votes(p.right,k,false);
        let i=votes(p.left,k,true)+votes(p.right,k,true);
        assert(r<=2 && i<=2);
        if covered(p,k,f){assert(i<=1);}
        assert(w*r+w*((2-r) as nat)==2*w) by(nonlinear_arith) requires r<=2;
        assert(w*i<=2*w) by(nonlinear_arith) requires i<=2;
        if covered(p,k,f){assert(w*i+w<=2*w) by(nonlinear_arith) requires i<=1;}
    }
}
/// The encoder extent together with the completed public writer determines
/// the original observer's first k bytes at this exact checkpoint.
pub proof fn returned_reading<S:crate::stream::Raw,M:crate::header::Monitor>(
    p:crate::public_layout::Public<S,M>,x:u8,y:u8,word:Bytes,end:usize,k:int)
    requires p.valid(),x<32,0<=k<=p.head().done()<=4,
        p.head().size()==cuts::third(x,y)+25,p.head().base().len()==88,
        end==88+p.head().done(),end<=word.len(),
        word.take(end as int)==p.head().base()+p.head().wire().take(p.head().done() as int),
        p.head().wire()==crate::offer::word_bytes(p.head().size()),
    ensures tester::at_cut(word,Some(end),k).early==Some(cuts::header(cuts::third(x,y)).take(k)),
        observer::vote(x,y,k,tester::at_cut(word,Some(end),k))==observer::threshold(cuts::third(x,y) as nat,word),
{
    cuts::family(x,y);
    let b=p.head().base();let h=p.head().wire();
    assert(h==cuts::header(cuts::third(x,y)) && h.len()==4);
    let n=p.head().done() as int;
    let prefix=word.take(end as int);
    assert forall|i:int| 0<=i<n implies #[trigger] word.subrange(88,end as int)[i]==h.take(n)[i] by {
        assert(word[88+i]==prefix[88+i]);
        assert(prefix[88+i]==(b+h.take(n))[88+i]);
    }
    assert(word.subrange(88,end as int) =~= h.take(n));
    assert(word.subrange(88,end as int).take(k) =~= h.take(k));
}
}
