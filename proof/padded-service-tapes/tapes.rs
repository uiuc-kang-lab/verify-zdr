//! Reserve two slots per launch, or consume each slot only when its source call is reached.
use vstd::prelude::*;
use crate::order::{self,Start,Key};
verus! {
pub type Tape=Seq<nat>;
pub type History=Seq<Start>;
pub struct Policy {
    pub start:spec_fn(History)->bool,
    pub static_key:spec_fn(History,nat)->Option<Key>,
    pub finish:spec_fn(History,Key)->bool,
    pub ephemeral:spec_fn(History,Key,nat)->Option<Seq<u8>>,
}
pub open spec fn step(p:Policy,h:History,t:Tape)->Start {
    if !(p.start)(h) {Start::Before} else {
        match (p.static_key)(h,t[0]) {
            Some(k) if (p.finish)(h,k)=>Start::Both(k,(p.ephemeral)(h,k,t[1])),
            k=>Start::Static(k),
        }
    }
}
pub open spec fn used(s:Start)->int {order::calls(s).len() as int}
pub proof fn sites(p:Policy,h:History,t:Tape)
    requires t.len()>=2,
    ensures !((p.start)(h)) ==> order::calls(step(p,h,t)).len()==0,
        (p.start)(h) ==> order::calls(step(p,h,t))[0]==order::Event::Static((p.static_key)(h,t[0])),
        match (p.static_key)(h,t[0]) {
            Some(k)=>(p.start)(h) && (p.finish)(h,k) ==> order::calls(step(p,h,t))==
                seq![order::Event::Static(Some(k)),order::Event::Ephemeral((p.ephemeral)(h,k,t[1]))],
            None=>true,
        },
{
    if (p.start)(h) {match (p.static_key)(h,t[0]) {Some(k)=>{if (p.finish)(h,k) {}},None=>{}}}
}
pub proof fn causal(p:Policy,h:History,t:Tape,v:Tape)
    requires t.len()>=2,v.len()>=used(step(p,h,t)),
        t.take(used(step(p,h,t)))==v.take(used(step(p,h,t))),
    ensures step(p,h,t)==step(p,h,v),0<=used(step(p,h,t))<=2,
{
    let n=used(step(p,h,t));
    assert forall|i:int|0<=i<n && i<t.len() implies #[trigger] t[i]==v[i] by {
        assert(t.take(n)[i]==t[i]);assert(v.take(n)[i]==v[i]);
    }
    if (p.start)(h) {
        match (p.static_key)(h,t[0]) {
            Some(k)=>{if (p.finish)(h,k) {assert(n==2);assert(t[1]==v[1]);}else{assert(n==1);}
                assert(t[0]==v[0]);},
            None=>{assert(n==1);assert(t[0]==v[0]);},
        }
    }
}
pub open spec fn trace(p:Policy,h:History,t:Tape,n:nat,fixed:bool)->History decreases n {
    if n==0 {h}else{
        let s=step(p,h,t);
        trace(p,h.push(s),t.skip(if fixed {2int}else{used(s)}),(n-1) as nat,fixed)
    }
}
// Inactive tickets go at the end, after all later consumed tickets.
pub open spec fn pack(p:Policy,h:History,t:Tape,n:nat)->Tape decreases n {
    if n==0 {t}else{
        let s=step(p,h,t);let k=used(s);
        t.take(k)+pack(p,h.push(s),t.skip(2),(n-1) as nat)+t.subrange(k,2)
    }
}
pub open spec fn unpack(p:Policy,h:History,t:Tape,n:nat)->Tape decreases n {
    if n==0 {t}else{
        let s=step(p,h,t);let k=used(s);let end=t.len()-(2-k);
        t.take(k)+t.skip(end)+unpack(p,h.push(s),t.subrange(k,end),(n-1) as nat)
    }
}
pub open spec fn valid(t:Tape,w:nat)->bool {forall|i:int|0<=i<t.len() ==> #[trigger] t[i]<w}
pub proof fn pieces(a:Tape,b:Tape,c:Tape,w:nat)
    ensures valid(a+b+c,w)==(valid(a,w) && valid(b,w) && valid(c,w)),
{
    let t=a+b+c;
    if valid(t,w){
        assert forall|i:int|0<=i<a.len() implies #[trigger] a[i]<w by {assert(t[i]==a[i]);}
        assert forall|i:int|0<=i<b.len() implies #[trigger] b[i]<w by {assert(t[a.len()+i]==b[i]);}
        assert forall|i:int|0<=i<c.len() implies #[trigger] c[i]<w by {assert(t[a.len()+b.len()+i]==c[i]);}
    }else if valid(a,w) && valid(b,w) && valid(c,w) {
        assert forall|i:int|0<=i<t.len() implies #[trigger] t[i]<w by {
            if i<a.len(){assert(t[i]==a[i]);}else if i<a.len()+b.len(){assert(t[i]==b[i-a.len()]);}
            else{assert(t[i]==c[i-a.len()-b.len()]);}
        }
    }
}
pub proof fn pack_inverse(p:Policy,h:History,t:Tape,n:nat,w:nat)
    requires 2*n<=t.len(),
    ensures unpack(p,h,pack(p,h,t,n),n)==t,pack(p,h,t,n).len()==t.len(),
        valid(pack(p,h,t,n),w)==valid(t,w),
    decreases n,
{
    if n>0 {
        let s=step(p,h,t);let k=used(s);causal(p,h,t,t);
        let a=t.take(k);let b=t.subrange(k,2);let rest=t.skip(2);
        let m=(n-1) as nat;let c=pack(p,h.push(s),rest,m);
        pack_inverse(p,h.push(s),rest,m,w);
        let u=pack(p,h,t,n);assert(u==a+c+b);assert(u.take(k) =~= a);
        causal(p,h,t,u);assert(step(p,h,u)==s);
        assert(u.skip(u.len()-b.len()) =~= b);
        assert(u.subrange(k,u.len()-b.len()) =~= c);
        assert(a+b+rest =~= t);
        pieces(a,b,rest,w);pieces(a,c,b,w);
    }
}
pub proof fn unpack_inverse(p:Policy,h:History,t:Tape,n:nat,w:nat)
    requires 2*n<=t.len(),
    ensures pack(p,h,unpack(p,h,t,n),n)==t,unpack(p,h,t,n).len()==t.len(),
        valid(unpack(p,h,t,n),w)==valid(t,w),
    decreases n,
{
    if n>0 {
        let s=step(p,h,t);let k=used(s);causal(p,h,t,t);let end=t.len()-(2-k);
        let a=t.take(k);let c=t.subrange(k,end);let b=t.skip(end);let m=(n-1) as nat;
        let r=unpack(p,h.push(s),c,m);unpack_inverse(p,h.push(s),c,m,w);
        let u=unpack(p,h,t,n);assert(u==a+b+r);assert(u.take(k) =~= a);
        causal(p,h,t,u);assert(u.subrange(k,2) =~= b);assert(u.skip(2) =~= r);
        assert(a+c+b =~= t);pieces(a,c,b,w);pieces(a,b,r,w);
    }
}
pub proof fn compact_trace(p:Policy,h:History,t:Tape,n:nat,suffix:Tape)
    requires 2*n<=t.len(),
    ensures trace(p,h,t,n,true)==trace(p,h,pack(p,h,t,n)+suffix,n,false),
    decreases n,
{
    if n>0 {
        let s=step(p,h,t);let k=used(s);causal(p,h,t,t);
        let rest=t.skip(2);let m=(n-1) as nat;let next=h.push(s);
        let tail=t.subrange(k,2)+suffix;let u=pack(p,h,t,n)+suffix;
        assert(u.take(k) =~= t.take(k));causal(p,h,t,u);
        assert(u.skip(k) =~= pack(p,next,rest,m)+tail);
        compact_trace(p,next,rest,m,tail);
    }
}
}
