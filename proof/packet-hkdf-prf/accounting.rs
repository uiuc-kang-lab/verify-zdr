use vstd::prelude::*;
use crate::reduction::*;
verus! {
pub open spec fn slots(p:Policy,f:Fresh,h:History,cache:History,n:nat)->nat decreases n {
    if n==0 {cache.len()} else {match p(h) {
        None=>cache.len(),Some(x)=>match lookup(cache,x) {
            Some(r)=>slots(p,f,h.push((x,r)),cache,(n-1) as nat),
            None=>{let r=f(cache.len(),x);slots(p,f,h.push((x,r)),cache.push((x,r)),(n-1) as nat)}
        }
    }}
}
pub proof fn count(p:Policy,f:Fresh,h:History,c:History,n:nat)
    ensures c.len()<=slots(p,f,h,c,n)<=c.len()+n, h.len()<=run(p,f,h,c,n).len()<=h.len()+n,
            slots(p,f,h,c,n)-c.len()<=run(p,f,h,c,n).len()-h.len(),decreases n,
{
    if n>0 {if let Some(x)=p(h) {match lookup(c,x) {
        Some(r)=>count(p,f,h.push((x,r)),c,(n-1) as nat),
        None=>{let r=f(c.len(),x);count(p,f,h.push((x,r)),c.push((x,r)),(n-1) as nat);}
    }}}
}
pub enum Meter { DrawBytes, HmacCalls, Challenge }
pub open spec fn fee(i:nat,j:nat,m:Meter)->nat {
    if i<j {match m {Meter::DrawBytes=>64,_=>0}}
    else if i==j {match m {Meter::Challenge=>2,_=>0}}
    else {match m {Meter::HmacCalls=>2,Meter::DrawBytes=>32,_=>0}}
}
pub open spec fn used(n:nat,j:nat,m:Meter)->nat {crate::finite::sum(n,|i:nat|fee(i,j,m))}
pub proof fn exact(n:nat,j:nat)
    ensures used(n,j,Meter::Challenge)==if n>j {2nat} else {0nat},
        used(n,j,Meter::HmacCalls)==if n>j {2*(n-j-1) as nat} else {0nat},
        used(n,j,Meter::DrawBytes)==64*(if n<j {n} else {j})+32*(if n>j {(n-j-1) as nat}else{0nat}),
    decreases n,
{
    if n>0 {let k=(n-1) as nat;exact(k,j);if k<j {}else if k==j {}}
}
pub proof fn budget(p:Policy,f:Fresh,j:nat,q:nat) requires j<q,
    ensures ({let n=slots(p,f,Seq::empty(),Seq::empty(),q);
        &&& n<=q && 2*n<=2*q
        &&& used(n,j,Meter::Challenge)<=2
        &&& used(n,j,Meter::HmacCalls)<=2*(q-j-1)
        &&& used(n,j,Meter::DrawBytes)<=32*(q+j-1)}),
{
    count(p,f,Seq::empty(),Seq::empty(),q);exact(slots(p,f,Seq::empty(),Seq::empty(),q),j);
}
// The hash calls in the linked HMAC process input ipad || message and
// opad || 32-byte digest, with no precomputed chaining state in this tester.
pub open spec fn blocks(n:nat)->nat {(n+72)/64}
pub proof fn compressions(n:nat) requires n==0 || n==1 || n==32 || n==33,
    ensures blocks(64+n)==2,blocks(64+32)==2,blocks(64+n)+blocks(64+32)==4,
{}
pub type Typed<X>=Seq<(X,Pair)>;
pub open spec fn visible<X>(ds:Typed<X>,enc:spec_fn(X)->Bytes)->History {
    ds.map(|_:int,r:(X,Pair)|(enc(r.0),r.1))
}
pub open spec fn typed_find<X>(c:Typed<X>,x:X)->Option<Pair> decreases c.len() {
    if c.len()==0 {None} else if c.last().0==x {Some(c.last().1)} else {typed_find(c.drop_last(),x)}
}
pub proof fn faithful<X>(c:Typed<X>,x:X,enc:spec_fn(X)->Bytes)
    requires forall|i:int|0<=i<c.len() && #[trigger] enc(c[i].0)==enc(x) ==> c[i].0==x,
    ensures typed_find(c,x)==lookup(visible(c,enc),enc(x)),decreases c.len(),
{
    if c.len()>0 {
        let p=c.drop_last();
        assert(visible(p,enc)=~=visible(c,enc).drop_last());
        assert(visible(c,enc).last()==(enc(c.last().0),c.last().1));
        assert(c.last()==c[c.len()-1]);
        assert forall|i:int|0<=i<p.len() && #[trigger] enc(p[i].0)==enc(x) implies p[i].0==x by {assert(p[i]==c[i]);}
        faithful(p,x,enc);
    }
}

pub open spec fn typed<X>(p:spec_fn(Typed<X>)->Option<X>,enc:spec_fn(X)->Bytes,
                          f:Fresh,h:Typed<X>,c:Typed<X>,n:nat)->Typed<X> decreases n {
    if n==0 {h} else {match p(h) {
        None=>h,Some(x)=>match typed_find(c,x) {
            Some(r)=>typed(p,enc,f,h.push((x,r)),c,(n-1) as nat),
            None=>{let r=f(c.len(),enc(x));typed(p,enc,f,h.push((x,r)),c.push((x,r)),(n-1) as nat)}
        }
    }}
}
pub open spec fn restored<X>(s:History,dec:spec_fn(Bytes)->X)->Typed<X> {s.map(|_:int,row:(Bytes,Pair)|(dec(row.0),row.1))}
pub open spec fn byte_policy<X>(p:spec_fn(Typed<X>)->Option<X>,enc:spec_fn(X)->Bytes,dec:spec_fn(Bytes)->X)->Policy {
    |hs:History|match p(restored(hs,dec)) {None=>None,Some(x)=>Some(enc(x))}
}
pub proof fn history<X>(p:spec_fn(Typed<X>)->Option<X>,enc:spec_fn(X)->Bytes,dec:spec_fn(Bytes)->X,
                        f:Fresh,h:Typed<X>,c:Typed<X>,n:nat)
    requires forall|x:X| #[trigger] dec(enc(x))==x,
    ensures visible(typed(p,enc,f,h,c,n),enc)==run(byte_policy(p,enc,dec),f,visible(h,enc),visible(c,enc),n),
    decreases n,
{
    assert(restored(visible(h,enc),dec)=~=h);
    if n>0 {if let Some(x)=p(h) {
        assert forall|i:int|0<=i<c.len() && #[trigger] enc(c[i].0)==enc(x) implies c[i].0==x by {
            assert(dec(enc(c[i].0))==c[i].0);assert(dec(enc(x))==x);
        }
        faithful(c,x,enc);
        let miss=typed_find(c,x).is_none();let r=typed_find(c,x).unwrap_or(f(c.len(),enc(x)));
        assert(visible(h.push((x,r)),enc)=~=visible(h,enc).push((enc(x),r)));
        if miss {
            assert(visible(c.push((x,r)),enc)=~=visible(c,enc).push((enc(x),r)));
            history(p,enc,dec,f,h.push((x,r)),c.push((x,r)),(n-1) as nat);
        } else {history(p,enc,dec,f,h.push((x,r)),c,(n-1) as nat);}
    }}
}
pub proof fn sealed_target(h:Hmac,d:Bytes,e:Bytes,k:nat,o:Oracle,p:Policy,q:nat)
    requires forall|i:nat| i<k ==> #[trigger] pair(d,i)==pair(e,i),
        forall|i:nat| k<i<q ==> #[trigger] salt(d,i)==salt(e,i),
    ensures run(p,expand_tester(h,d,k,o),Seq::empty(),Seq::empty(),q)
          ==run(p,expand_tester(h,e,k,o),Seq::empty(),Seq::empty(),q)
{
    let f=expand_tester(h,d,k,o);let g=expand_tester(h,e,k,o);
    assert forall|i:nat,x:Bytes|i<q implies #[trigger] f(i,x)==g(i,x) by {
        if i<k {} else if i>k {}
    }
    crate::reduction::agrees(p,f,g,Seq::empty(),Seq::empty(),q,q);
}
}
