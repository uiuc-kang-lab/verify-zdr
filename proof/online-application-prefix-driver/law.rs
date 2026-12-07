pub mod online_law {
use super::*;
use online_prefix::{Band,Rows,End,Report,pick,perm,width,walk};
use application_prefix::{self as ap,Word,Edge,TestCut};
use ap::branching::{support,allocation,enough,shared_next};
use stopped_public_observer::{Rule,Cut,Item,cut,step};
verus! {
pub open spec fn count(n:nat,f:spec_fn(nat)->nat)->nat decreases n {
    if n==0 {0} else {count((n-1) as nat,f)+f((n-1) as nat)}
}
pub proof fn equal(n:nat,f:spec_fn(nat)->nat,g:spec_fn(nat)->nat)
    requires forall|i:nat|i<n ==> #[trigger]f(i)==g(i),
    ensures count(n,f)==count(n,g), decreases n,
{if n>0 {equal((n-1) as nat,f,g);}}
pub proof fn constant(n:nat,f:spec_fn(nat)->nat,c:nat)
    requires forall|i:nat|i<n ==> #[trigger]f(i)==c,
    ensures count(n,f)==n*c,decreases n,
{
    if n>0 {let m=(n-1) as nat;constant(m,f,c);
        assert(n*c==m*c+c) by(nonlinear_arith) requires n==m+1;}
    else {assert(n*c==0) by(nonlinear_arith) requires n==0;}
}
pub proof fn split(a:nat,b:nat,f:spec_fn(nat)->nat)
    ensures count(a+b,f)==count(a,f)+count(b,|i:nat|f(a+i)),decreases b,
{
    if b>0 {let k=(b-1) as nat;split(a,k,f);assert(a+b-1==a+k);}
}
pub proof fn reflected(n:nat,f:spec_fn(nat)->nat)
    ensures count(n,|i:nat|f((n-1-i) as nat))==count(n,f),decreases n,
{
    if n>0 {
        let k=(n-1) as nat;let g=|j:nat|f(j+1);
        reflected(k,g);split(1,k,f);
        let a=|i:nat|f((n-1-i) as nat);let b=|i:nat|g((k-1-i) as nat);
        assert forall|i:nat|i<k implies #[trigger]a(i)==b(i) by {}
        equal(k,a,b);
        assert((|i:nat|f(1+i)) =~= g);
        reveal_with_fuel(count,2);assert(count(1,f)==f(0));
    }
}
pub open spec fn score(p:Report,test:TestCut<u32>)->nat {
    if (p.end==End::Stopped || p.end==End::Exhausted) && test(p.cut) {1}else{0}
}
pub open spec fn distribute(bs:Seq<Band>,v:spec_fn(Band,nat)->nat)->nat decreases bs.len() {
    if bs.len()==0 {0} else {count(bs[0].width as nat,|i:nat|v(bs[0],i))+distribute(bs.skip(1),v)}
}
pub open spec fn selected(bs:Seq<Band>,i:nat,v:spec_fn(Band,nat)->nat)->nat {
    match pick(bs,i).0 {None=>0,Some((b,k))=>v(b,k)}
}
pub proof fn intervals(bs:Seq<Band>,v:spec_fn(Band,nat)->nat)
    ensures count(width(bs),|i:nat|selected(bs,i,v))==distribute(bs,v),decreases bs.len(),
{
    if bs.len()>0 {
        let a=bs[0].width as nat;let rest=bs.skip(1);let n=width(rest);
        let f=|i:nat|selected(bs,i,v);let g=|i:nat|selected(rest,i,v);
        split(a,n,f);intervals(rest,v);
        assert forall|i:nat|i<a implies #[trigger]f(i)==v(bs[0],i) by {}
        equal(a,f,|i:nat|v(bs[0],i));
        let tail=|i:nat|f(a+i);
        assert forall|i:nat|i<n implies #[trigger]tail(i)==g(i) by {}
        equal(n,tail,g);
    }
}
pub open spec fn layout<K>(t:Rows,l:Law<Word<u32>>,id:nat,w:nat,h:Word<u32>,s:K,r:Rule<K,u32>,d:nat)->bool
    decreases d,
{
    if w==0 || d==0 || cut(s,r,h).done() {true}
    else {let ks=support(l,h);let bs=t[id as int];
        &&& id<t.len() && width(bs)==w && ks.len()==bs.len()
        &&& forall|i:int|0<=i<bs.len() ==> {let b=#[trigger]bs[i];let e=b.edge();
            &&& e==ks[i] && b.width==ap::cell(l,h,e,ap::any())
            &&& match e {None=>true,Some(x)=>layout(t,l,b.child as nat,b.width as nat,h.push(x),s,r,(d-1) as nat)}
        }
    }
}
// Equal published items select exactly one public child, independently of
// which residual ticket in that item interval the sampler carried.
pub proof fn public_child<K>(t:Rows,l:Law<Word<u32>>,id:nat,w:nat,h:Word<u32>,s:K,r:Rule<K,u32>,
    d:nat,i:int,j:int)
    requires layout(t,l,id,w,h,s,r,d),w>0,d>0,!cut(s,r,h).done(),
        0<=i<t[id as int].len(),0<=j<t[id as int].len(),
        t[id as int][i].edge()==t[id as int][j].edge(),
    ensures i==j,t[id as int][i].child==t[id as int][j].child,
{
    let bs=t[id as int];let ks=support(l,h);ap::branching::partition_support(l,h,ap::any());
    assert(bs[i].edge()==ks[i] && bs[j].edge()==ks[j]);
}

proof fn summands(bs:Seq<Band>,ks:Seq<Edge<u32>>,v:spec_fn(Band,nat)->nat,pay:spec_fn(Edge<u32>)->nat)
    requires bs.len()==ks.len(),forall|i:int|0<=i<bs.len() ==>
        (#[trigger]bs[i]).edge()==ks[i] && count(bs[i].width as nat,|j:nat|v(bs[i],j))==pay(ks[i]),
    ensures distribute(bs,v)==ap::sum(ks,pay),decreases bs.len(),
{
    if bs.len()>0 {
        let rest=bs.skip(1);let tail=ks.skip(1);
        assert forall|i:int|0<=i<rest.len() implies (#[trigger]rest[i]).edge()==tail[i] &&
            count(rest[i].width as nat,|j:nat|v(rest[i],j))==pay(tail[i]) by {assert(rest[i]==bs[i+1] && tail[i]==ks[i+1]);}
        summands(rest,tail,v,pay);sum_first(ks,pay);
        assert(bs[0].edge()==ks[0]);
    }
}
proof fn sum_first<T>(ks:Seq<T>,f:spec_fn(T)->nat)
    requires ks.len()>0,ensures ap::sum(ks,f)==f(ks[0])+ap::sum(ks.skip(1),f),decreases ks.len(),
{
    reveal_with_fuel(ap::sum,2);
    if ks.len()>1 {let p=ks.drop_last();sum_first(p,f);assert(p[0]==ks[0]);
        assert(ks.skip(1).drop_last() =~= p.skip(1));assert(ks.skip(1).last()==ks.last());}
    else {assert(ks.last()==ks[0]);}
}
pub proof fn execution_credit<K>(t:Rows,l:Law<Word<u32>>,id:nat,w:nat,h:Word<u32>,s:K,r:Rule<K,u32>,bits:Seq<bool>,test:TestCut<u32>)
    requires layout(t,l,id,w,h,s,r,bits.len()),
    ensures count(w,|i:nat|score(walk(t,id,w,i,bits,s,r,cut(s,r,h)),test))
        ==ap::credited(allocation(l,1),s,r,h,w,bits.len(),test),decreases bits.len(),
{
    let c=cut(s,r,h);let d=bits.len();let tree=allocation(l,1);
    let run=|i:nat|score(walk(t,id,w,i,bits,s,r,c),test);
    if w==0 {}
    else if c.done() {constant(w,run,if test(c){1}else{0});}
    else if d==0 {constant(w,run,0);}
    else {
        let rest=bits.skip(1);let bs=t[id as int];let ks=support(l,h);
        let value=|b:Band,j:nat|match b.edge() {
            None=>if test(c){1nat}else{0nat},
            Some(x)=>score(walk(t,b.child as nat,b.width as nat,j,rest,s,r,step(s,r,c,x)),test)
        };
        let f=|i:nat|selected(bs,i,value);let flipped=|i:nat|f(perm(w,i,bits[0]));
        assert forall|i:nat|i<w implies #[trigger]run(i)==flipped(i) by {
            let j=perm(w,i,bits[0]);match pick(bs,j).0 {None=>{},Some((b,k))=>{match b.edge(){None=>{},Some(x)=>{}}}}
        }
        equal(w,run,flipped);
        if bits[0] {reflected(w,f);assert(flipped =~= (|i:nat|f((w-1-i) as nat)));} else {assert(flipped =~= f);}
        intervals(bs,value);
        let pay=ap::parts(tree,s,r,h,rest.len(),test);
        assert forall|i:int|0<=i<bs.len() implies (#[trigger]bs[i]).edge()==ks[i] &&
            count(bs[i].width as nat,|j:nat|value(bs[i],j))==pay(ks[i]) by {
            let b=bs[i];let w1=b.width as nat;let e=b.edge();assert(e==ks[i]);
            if let Some(x)=e {
                assert(h.push(x).drop_last() =~= h);assert(h.push(x).last()==x);
                assert(cut(s,r,h.push(x))==step(s,r,c,x));
                execution_credit(t,l,b.child as nat,w1,h.push(x),s,r,rest,test);
                assert((|j:nat|value(b,j)) =~= (|j:nat|score(walk(t,b.child as nat,w1,j,rest,s,r,cut(s,r,h.push(x))),test)));
            } else {constant(w1,|j:nat|value(b,j),if test(c){1}else{0});}
        }
        summands(bs,ks,value,pay);
    }
}
proof fn self_rates<K>(l:Law<Word<u32>>,h:Word<u32>,s:K,r:Rule<K,u32>,d:nat)
    ensures shared_next(l,l,s,r,h,d),decreases d,
{
    if d>0 {
        let ks=support(l,h);
        assert forall|i:int|0<=i<ks.len() implies match #[trigger]ks[i] {
            Some(x)=>shared_next(l,l,s,r,h.push(x),(d-1) as nat),None=>true,
        } by {if let Some(x)=ks[i]{self_rates(l,h.push(x),s,r,(d-1) as nat);}}
    }
}
proof fn extends<K>(t:Rows,id:nat,w:nat,j:nat,bits:Seq<bool>,s:K,r:Rule<K,u32>,c:Cut<u32>)
    ensures c.seen.is_prefix_of(walk(t,id,w,j,bits,s,r,c).cut.seen),decreases bits.len(),
{
    if !c.done() && bits.len()>0 && id<t.len() && j<w {
        if let Some((b,k))=pick(t[id as int],perm(w,j,bits[0])).0 {
            if let Some(x)=b.edge() {
                let next=step(s,r,c,x);
                extends(t,b.child as nat,b.width as nat,k,bits.skip(1),s,r,next);
                let last=walk(t,b.child as nat,b.width as nat,k,bits.skip(1),s,r,next).cut.seen;
                assert forall|a:int|0<=a<c.seen.len() implies #[trigger]c.seen[a]==last[a] by {assert(next.seen[a]==c.seen[a]);}
            }
        }
    }
}
pub proof fn causal<K>(t:Rows,id:nat,w:nat,j:nat,a:Seq<bool>,b:Seq<bool>,s:K,r:Rule<K,u32>,c:Cut<u32>)
    requires a.is_prefix_of(b),
    ensures ({let short=walk(t,id,w,j,a,s,r,c);let long=walk(t,id,w,j,b,s,r,c);
        short.cut.seen.is_prefix_of(long.cut.seen) && (short.end!=End::Horizon ==> long==short)}),
    decreases a.len(),
{
    if a.len()==0 {extends(t,id,w,j,b,s,r,c);}
    else if !c.done() && id<t.len() && j<w {
        assert(a[0]==b[0]);
        if let Some((band,k))=pick(t[id as int],perm(w,j,a[0])).0 {
            if let Some(x)=band.edge() {
                assert forall|i:int|0<=i<a.skip(1).len() implies #[trigger]a.skip(1)[i]==b.skip(1)[i] by {
                    assert(a[i+1]==b[i+1]);}
                causal(t,band.child as nat,band.width as nat,k,a.skip(1),b.skip(1),s,r,step(s,r,c,x));
            }
        }
    }
}
pub proof fn stopped_law<K>(t:Rows,l:Law<Word<u32>>,s:K,r:Rule<K,u32>,bits:Seq<bool>,f:TestCut<u32>)
    requires layout(t,l,0,weight(l),Seq::empty(),s,r,bits.len()),enough(l,Seq::empty(),bits.len()),
    ensures count(weight(l),|j:nat|score(walk(t,0,weight(l),j,bits,s,r,cut(s,r,Seq::empty())),f))
        ==stopped_public_law::yes(l,|x:Word<u32>|f(cut(s,r,x))),
{
    let h=Seq::empty();self_rates(l,h,s,r,bits.len());branching_root::at_depth(l,l,s,r,f,bits.len());
    execution_credit(t,l,0,weight(l),h,s,r,bits,f);ap::root_votes(l,|x:Word<u32>|f(cut(s,r,x)));
}
}
}
