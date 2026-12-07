pub mod native_posterior {
use super::*;
use online_prefix::{Band,Rows,pick,perm,width};
use online_law::{count,constant,equal,split,reflected,layout,public_child};
use native_receipt::{Node,child};
use application_prefix::Word;
use stopped_public_observer::{Item,Rule,cut};
verus! {
pub struct Hop {pub before:Node,pub after:Node,pub x:Item<u32>,pub slot:int,pub flip:bool}
pub open spec fn offset(bs:Seq<Band>,i:int)->nat decreases bs.len() {
    if i<=0 || bs.len()==0 {0} else {bs[0].width as nat+offset(bs.skip(1),i-1)}
}
pub open spec fn distinct(bs:Seq<Band>,i:int)->bool{
    forall|k:int|0<=k<bs.len() && k!=i ==> (#[trigger]bs[k]).edge()!=bs[i].edge()
}
pub open spec fn valid(t:Rows,h:Hop)->bool{
    let bs=t[h.before.id as int];let b=bs[h.slot];
    h.before.id<t.len() && width(bs)==h.before.mass && 0<=h.slot<bs.len() &&
    b.edge()==Some(h.x) && b.width>0 && h.after==child(b) && distinct(bs,h.slot)
}
pub proof fn issued<K>(t:Rows,l:Law<Word<u32>>,a:Hop,h:Word<u32>,s:K,r:Rule<K,u32>,d:nat)
    requires a.before.mass>0,d>0,!cut(s,r,h).done(),layout(t,l,a.before.id as nat,a.before.mass as nat,h,s,r,d),
        ({let bs=t[a.before.id as int];0<=a.slot<bs.len() && bs[a.slot].width>0 && bs[a.slot].edge()==Some(a.x) && child(bs[a.slot])==a.after}),
    ensures valid(t,a),a.after.mass==application_prefix::whole(l,h.push(a.x)),
        layout(t,l,a.after.id as nat,a.after.mass as nat,h.push(a.x),s,r,(d-1) as nat),
{
    let n=a.before;let bs=t[n.id as int];native_receipt::progress(t,l,n,h,s,r,d,a.slot,a.x);
    assert forall|k:int|0<=k<bs.len() && k!=a.slot implies (#[trigger]bs[k]).edge()!=bs[a.slot].edge()
        by {if bs[k].edge()==bs[a.slot].edge(){public_child(t,l,n.id as nat,n.mass as nat,h,s,r,d,k,a.slot);}}
}
pub open spec fn reached(bs:Seq<Band>,j:nat,x:Item<u32>)->Option<(Node,nat)> {
    match pick(bs,j).0{Some((b,k))=>if b.edge()==Some(x){Some((child(b),k))}else{None},None=>None}
}
proof fn absent(bs:Seq<Band>,x:Item<u32>,j:nat)
    requires forall|k:int|0<=k<bs.len() ==> (#[trigger]bs[k]).edge()!=Some(x),
    ensures reached(bs,j,x)==None,decreases bs.len(),
{
    if bs.len()>0{
        assert(bs[0].edge()!=Some(x));let tail=bs.skip(1);
        assert forall|k:int|0<=k<tail.len() implies (#[trigger]tail[k]).edge()!=Some(x) by {assert(tail[k]==bs[k+1]);}
        absent(tail,x,(j-bs[0].width) as nat);
    }
}
pub proof fn interval(bs:Seq<Band>,i:int,j:nat)
    requires 0<=i<bs.len(),bs[i].edge().is_some(),distinct(bs,i),
    ensures ({let b=bs[i];let a=offset(bs,i);let x=b.edge().unwrap();
        &&& a+b.width<=width(bs)
        &&& reached(bs,j,x)==if a<=j<a+b.width {Some((child(b),(j-a) as nat))}else{None}}),decreases bs.len(),
{
    let tail=bs.skip(1);let b=bs[i];let x=b.edge().unwrap();let q=bs[0].width;
    if i==0 {
        assert forall|k:int|0<=k<tail.len() implies (#[trigger]tail[k]).edge()!=Some(x) by{assert(tail[k]==bs[k+1]);}
        absent(tail,x,(j-q) as nat);
    }else{
        assert(tail[i-1]==b && bs[0].edge()!=Some(x));
        assert forall|k:int|0<=k<tail.len() && k!=i-1 implies (#[trigger]tail[k]).edge()!=tail[i-1].edge()
            by{assert(tail[k]==bs[k+1]);}
        interval(tail,i-1,(j-q) as nat);
    }
}
pub open spec fn start(t:Rows,a:Hop)->nat {offset(t[a.before.id as int],a.slot)}
pub open spec fn forward(t:Rows,a:Hop,j:nat)->Option<nat> {
    let y=reached(t[a.before.id as int],perm(a.before.mass as nat,j,a.flip),a.x);
    match y {Some((p,k))=>if p==a.after {Some(k)}else{None},None=>None}
}
pub open spec fn inverse(t:Rows,a:Hop,k:nat)->nat {perm(a.before.mass as nat,start(t,a)+k,a.flip)}
pub proof fn inverse_step(t:Rows,a:Hop,j:nat,k:nat)
    requires valid(t,a),j<a.before.mass,k<a.after.mass,
    ensures (forward(t,a,j)==Some(k))==(j==inverse(t,a,k)),
        inverse(t,a,k)<a.before.mass,forward(t,a,inverse(t,a,k))==Some(k),
        forward(t,a,j).is_some() ==> forward(t,a,j).unwrap()<a.after.mass,
{
    let bs=t[a.before.id as int];let w=a.before.mass as nat;
    interval(bs,a.slot,perm(w,j,a.flip));interval(bs,a.slot,start(t,a)+k);
    assert(perm(w,inverse(t,a,k),a.flip)==start(t,a)+k);
}
pub open spec fn chain(t:Rows,src:Node,dst:Node,legs:Seq<Hop>)->bool decreases legs.len(){
    if legs.len()==0 {src==dst} else {
        let a=legs[0];a.before==src && valid(t,a) && chain(t,a.after,dst,legs.skip(1))
    }
}
pub open spec fn descend(t:Rows,legs:Seq<Hop>,j:nat)->Option<nat> decreases legs.len(){
    if legs.len()==0 {Some(j)}else{match forward(t,legs[0],j){None=>None,Some(k)=>descend(t,legs.skip(1),k)}}
}
pub open spec fn lift(t:Rows,legs:Seq<Hop>,k:nat)->nat decreases legs.len(){
    if legs.len()==0{k}else{inverse(t,legs[0],lift(t,legs.skip(1),k))}
}
pub proof fn invert(t:Rows,src:Node,dst:Node,legs:Seq<Hop>,j:nat,k:nat)
    requires chain(t,src,dst,legs),j<src.mass,k<dst.mass,
    ensures (descend(t,legs,j)==Some(k))==(j==lift(t,legs,k)),
        lift(t,legs,k)<src.mass,descend(t,legs,lift(t,legs,k))==Some(k),
        descend(t,legs,j).is_some() ==> descend(t,legs,j).unwrap()<dst.mass,decreases legs.len(),
{
    if legs.len()>0 {
        let a=legs[0];let rest=legs.skip(1);invert(t,a.after,dst,rest,0,k);
        let v=lift(t,rest,k);inverse_step(t,a,j,v);
        if let Some(mid)=forward(t,a,j){invert(t,a.after,dst,rest,mid,k);}
    }
}
pub open spec fn marked(opt:Option<nat>,vote:spec_fn(nat)->nat)->nat{
    match opt{None=>0,Some(k)=>vote(k)}
}
pub proof fn transfer_step(t:Rows,a:Hop,v:spec_fn(nat)->nat)
    requires valid(t,a),
    ensures count(a.before.mass as nat,|j:nat|marked(forward(t,a,j),v))==count(a.after.mass as nat,v),
{
    let w=a.before.mass as nat;let q=a.after.mass as nat;let lo=start(t,a);
    let f=|i:nat| if lo<=i<lo+q {v((i-lo) as nat)} else {0nat};
    let g=|j:nat|marked(forward(t,a,j),v);
    let permuted=|i:nat|f(perm(w,i,a.flip));
    assert forall|i:nat|i<w implies #[trigger]g(i)==permuted(i) by {
        interval(t[a.before.id as int],a.slot,perm(w,i,a.flip));
    }
    equal(w,g,permuted);
    if a.flip {reflected(w,f);assert(permuted =~= (|i:nat|f((w-1-i) as nat)));}
    else {assert(permuted =~= f);}
    interval(t[a.before.id as int],a.slot,0);let tail=(w-lo-q) as nat;
    split(lo,q,f);split(lo+q,tail,f);constant(lo,f,0);constant(tail,|j:nat|f(lo+q+j),0);
    equal(q,|j:nat|f(lo+j),v);
}
pub proof fn posterior(t:Rows,src:Node,dst:Node,legs:Seq<Hop>,vote:spec_fn(nat)->nat)
    requires chain(t,src,dst,legs),
    ensures count(src.mass as nat,|j:nat|marked(descend(t,legs,j),vote))==count(dst.mass as nat,vote),
    decreases legs.len(),
{
    if legs.len()==0{assert((|j:nat|marked(descend(t,legs,j),vote)) =~= vote);}
    else {
        let a=legs[0];let rest=legs.skip(1);let v=|k:nat|marked(descend(t,rest,k),vote);
        transfer_step(t,a,v);posterior(t,a.after,dst,rest,vote);
        assert((|j:nat|marked(forward(t,a,j),v)) =~= (|j:nat|marked(descend(t,legs,j),vote))) by {
            assert forall|j:nat|marked(forward(t,a,j),v)==#[trigger]marked(descend(t,legs,j),vote)
                by {match forward(t,a,j){None=>{},Some(k)=>{}}}
        }
    }
}
}
}
