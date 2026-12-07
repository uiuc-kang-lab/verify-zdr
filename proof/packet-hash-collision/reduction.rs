use vstd::prelude::*;
use crate::{finite,noise::{Primitives,Secret}};
verus! {
pub type Bytes=Seq<u8>;
pub type Input=(Bytes,Bytes);
pub type Point=(Bytes,Bytes);
pub type Compression=spec_fn(Point)->Bytes;
pub open spec fn message(x:Input)->Bytes {x.0+x.1}
pub open spec fn valid(x:Input)->bool {x.0.len()==32 && message(x).len()<2305843009213693952nat}
pub open spec fn count(n:nat)->nat {(n+72)/64}
pub open spec fn trailer(n:nat)->Bytes {finite::bytes(8*n,8)}
pub open spec fn padded(m:Bytes)->Bytes {
    m.push(128u8)+Seq::new((64*count(m.len())-m.len()-9) as nat,|_:int| 0u8)+trailer(m.len())
}
pub open spec fn blocks(m:Bytes)->Seq<Bytes> {
    Seq::new(count(m.len()),|i:int|padded(m).subrange(64*i,64*(i+1)))
}
pub fn source<P:Primitives>(p:&mut P,previous:&[u8;32],part:&[u8])->(out:P::Secret)
    ensures out.view()==P::sha(message((previous@,part@))),out.view().len()==32,
{p.hash(previous,part)}
pub proof fn padding(m:Bytes)
    requires m.len()<2305843009213693952nat,
    ensures 1<=count(m.len())<=36028797018963969nat,
        m.len()+9<=64*count(m.len())<=m.len()+72,
        padded(m).len()==64*count(m.len()),padded(m).take(m.len() as int)==m,
        padded(m)[m.len() as int]==128u8,
        forall|i:int|m.len()<i<64*count(m.len())-8 ==> #[trigger] padded(m)[i]==0u8,
        blocks(m).last().subrange(56,64)==trailer(m.len()),
        finite::rank(trailer(m.len()))==8*m.len(),
{
    assert(finite::power(256,8)==18446744073709551616nat) by(compute);
    finite::rank_roundtrip(8*m.len(),8);
    assert(padded(m).take(m.len() as int) =~= m);
    assert(blocks(m).last().subrange(56,64) =~= trailer(m.len()));
}
pub proof fn equal_blocks(x:Input,y:Input)
    requires valid(x),valid(y),blocks(message(x))==blocks(message(y)),
    ensures x==y,
{
    let a=message(x);let b=message(y);padding(a);padding(b);
    assert(a.len()==b.len());
    assert forall|i:int|0<=i<a.len() implies #[trigger] a[i]==b[i] by {
        let k=i/64;let j=i%64;
        assert(blocks(a)[k][j]==a[i]);assert(blocks(b)[k][j]==b[i]);
    }
    assert(a =~= b);
    assert(a.take(32) =~= x.0);assert(b.take(32) =~= y.0);
    assert(a.skip(32) =~= x.1);assert(b.skip(32) =~= y.1);
}
pub open spec fn state(c:Compression,iv:Bytes,b:Seq<Bytes>,k:nat)->Bytes
    decreases k,
{if k==0 {iv} else {c((state(c,iv,b,(k-1) as nat),b[k-1]))}}
pub open spec fn point(c:Compression,iv:Bytes,b:Seq<Bytes>,i:int)->Point
{(state(c,iv,b,i as nat),b[i])}
pub open spec fn merge(c:Compression,u:Point,v:Point)->bool {u!=v && c(u)==c(v)}
pub open spec fn hash(c:Compression,iv:Bytes,x:Input)->Bytes {
    let b=blocks(message(x));state(c,iv,b,b.len())
}
proof fn aligned(c:Compression,iv:Bytes,a:Seq<Bytes>,b:Seq<Bytes>,k:nat)
    requires k<=a.len(),k<=b.len(),state(c,iv,a,k)==state(c,iv,b,k),
        exists|i:int|0<=i<k && a[i]!=b[i],
    ensures exists|i:int|0<=i<k && merge(c,point(c,iv,a,i),point(c,iv,b,i)),
    decreases k,
{
    let j=choose|i:int|0<=i<k && a[i]!=b[i];
    let i=k as int-1;let u=point(c,iv,a,i);let v=point(c,iv,b,i);
    if u==v {
        assert(j<i);aligned(c,iv,a,b,i as nat);
        let h=choose|h:int|0<=h<i && merge(c,point(c,iv,a,h),point(c,iv,b,h));
        assert(0<=h<k);
    } else {assert(merge(c,u,v));}
}
pub proof fn extract(c:Compression,iv:Bytes,x:Input,y:Input)
    requires valid(x),valid(y),x!=y,hash(c,iv,x)==hash(c,iv,y),
    ensures ({
        let a=blocks(message(x));let b=blocks(message(y));
        exists|i:int,j:int| 0<=i<a.len() && 0<=j<b.len()
            && merge(c,point(c,iv,a,i),point(c,iv,b,j))
            && point(c,iv,a,i).1.len()==64 && point(c,iv,b,j).1.len()==64
    }),
{
    let m=message(x);let n=message(y);let a=blocks(m);let b=blocks(n);padding(m);padding(n);
    if a.len()==b.len() {
        if a =~= b {equal_blocks(x,y);}
        assert(exists|i:int|0<=i<a.len() && a[i]!=b[i]);
        aligned(c,iv,a,b,a.len());
        let i=choose|i:int|0<=i<a.len() && merge(c,point(c,iv,a,i),point(c,iv,b,i));
        assert(a[i].len()==64 && b[i].len()==64);
    } else {
        let i=a.len() as int-1;let j=b.len() as int-1;
        assert(a.last()!=b.last());assert(merge(c,point(c,iv,a,i),point(c,iv,b,j)));
        assert(a[i].len()==64 && b[j].len()==64);
    }
}
pub proof fn widths(c:Compression,iv:Bytes,m:Bytes,i:nat)
    requires m.len()<2305843009213693952nat,iv.len()==32,i<blocks(m).len(),
        forall|p:Point|p.0.len()==32 && p.1.len()==64 ==> #[trigger] c(p).len()==32,
    ensures point(c,iv,blocks(m),i as int).0.len()==32 && point(c,iv,blocks(m),i as int).1.len()==64,
    decreases i,
{
    padding(m);let b=blocks(m);assert(b[i as int].len()==64);
    if i>0 {widths(c,iv,m,(i-1) as nat);assert(c(point(c,iv,b,i-1)).len()==32);}
}
}

verus! {
pub proof fn merge_sound(c:Compression,u:Point,v:Point)
    requires merge(c,u,v),
    ensures u!=v,c(u)==c(v),
{}
}
