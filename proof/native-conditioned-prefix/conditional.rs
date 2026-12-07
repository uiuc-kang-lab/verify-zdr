pub mod native_conditional {
use super::*;
use native_receipt::{Node,child};
use native_posterior::{Hop,chain,valid,descend,forward,marked,reached,inverse_step,posterior,issued};
use online_prefix::{Band,Rows,Report,End,rows,walk,pick,perm,Counts};
use online_law::{count,equal,score,layout};
use application_prefix::{self as ap,Word,TestCut,branching::{enough,shared_next,allocation}};
use stopped_public_observer::{Watch,Rule,PublicRule,Item,Cut,cut,step};
verus! {
pub open spec fn history(h:Word<u32>,legs:Seq<Hop>)->Word<u32> decreases legs.len(){
    if legs.len()==0 {h}else{history(h.push(legs[0].x),legs.skip(1))}
}
pub open spec fn flips(legs:Seq<Hop>)->Seq<bool> {legs.map(|_,a:Hop|a.flip)}
pub open spec fn active<K>(s:K,r:Rule<K,u32>,h:Word<u32>,legs:Seq<Hop>)->bool decreases legs.len(){
    cut(s,r,h).seen==h && (legs.len()==0 || (!cut(s,r,h).done() && active(s,r,h.push(legs[0].x),legs.skip(1))))
}
proof fn extends(h:Word<u32>,legs:Seq<Hop>)
    ensures h.is_prefix_of(history(h,legs)),history(h,legs).len()==h.len()+legs.len(),decreases legs.len(),
{
    if legs.len()>0 {let next=h.push(legs[0].x);extends(next,legs.skip(1));let out=history(next,legs.skip(1));
        assert forall|i:int|0<=i<h.len() implies #[trigger]h[i]==out[i] by{assert(next[i]==h[i]);}}
}
proof fn starts<K>(t:Rows,p:Node,k:nat,bits:Seq<bool>,s:K,r:Rule<K,u32>,c:Cut<u32>)
    ensures c.seen.is_prefix_of(walk(t,p.id as nat,p.mass as nat,k,bits,s,r,c).cut.seen),
{
    let empty=Seq::empty();assert(empty.is_prefix_of(bits));online_law::causal(t,p.id as nat,p.mass as nat,k,empty,bits,s,r,c);
}
// On the complete actual driver trace, selection is precisely an observed prefix.
// Later votes and random bits never decide whether the prefix has occurred.
pub proof fn pathwise<K>(t:Rows,src:Node,dst:Node,legs:Seq<Hop>,h:Word<u32>,s:K,r:Rule<K,u32>,j:nat,future:Seq<bool>)
    requires chain(t,src,dst,legs),active(s,r,h,legs),j<src.mass,
    ensures ({let target=history(h,legs);let found=descend(t,legs,j);let c=cut(s,r,h);
        let p=walk(t,src.id as nat,src.mass as nat,j,flips(legs)+future,s,r,c);
        &&& found.is_some()==target.is_prefix_of(p.cut.seen)
        &&& match found {None=>true,Some(k)=>{let q=walk(t,dst.id as nat,dst.mass as nat,k,future,s,r,cut(s,r,target));
            k<dst.mass && q.cut==p.cut && q.end==p.end}}
    }),decreases legs.len(),
{
    let c=cut(s,r,h);
    if legs.len()==0 {assert(flips(legs)+future =~= future);starts(t,src,j,future,s,r,c);}
    else {
        let a=legs[0];let tail=legs.skip(1);let next=h.push(a.x);let all=flips(legs)+future;
        let bs=t[src.id as int];let v=perm(src.mass as nat,j,a.flip);
        assert(all[0]==a.flip);assert(all.skip(1) =~= flips(tail)+future);
        extends(next,tail);let target=history(next,tail);
        assert(next.is_prefix_of(target));assert(next[h.len() as int]==a.x);
        assert(next[h.len() as int]==target[h.len() as int]);
        assert(next.drop_last() =~= h);assert(next.last()==a.x);assert(cut(s,r,next)==step(s,r,c,a.x));
        native_posterior::interval(bs,a.slot,v);
        match pick(bs,v).0 {
            None=>{},Some((b,k))=>match b.edge(){
                None=>{},Some(x)=>{
                    let current=step(s,r,c,x);
                    if x==a.x{
                        assert(reached(bs,v,a.x)==Some((child(b),k)));
                        assert(child(b)==a.after && k<a.after.mass);
                        pathwise(t,a.after,dst,tail,next,s,r,k,future);
                    }else{
                        starts(t,child(b),k,all.skip(1),s,r,current);
                        let observed=walk(t,b.child as nat,b.width as nat,k,all.skip(1),s,r,current);
                        assert(current.seen==h.push(x));assert(current.seen.is_prefix_of(observed.cut.seen));
                        assert(current.seen[h.len() as int]==x);assert(current.seen[h.len() as int]==observed.cut.seen[h.len() as int]);
                        if target.is_prefix_of(observed.cut.seen){assert(target[h.len() as int]==observed.cut.seen[h.len() as int]);}
                    }
                }
            }
        }
    }
}
proof fn shorter(l:Law<Word<u32>>,h:Word<u32>,x:Item<u32>,d:nat)
    requires d>0,enough(l,h,d),ensures enough(l,h.push(x),(d-1) as nat),
{
    let next=h.push(x);
    assert forall|i:int|0<=i<l.len() && (#[trigger]l[i]).1>0 && next.is_prefix_of(l[i].0) implies
        l[i].0.len()<next.len()+((d-1) as nat) by {
        let w=l[i].0;assert forall|k:int|0<=k<h.len() implies #[trigger]h[k]==w[k] by{assert(next[k]==h[k]);}
        assert(h.is_prefix_of(w));}
}
pub proof fn survive<K>(t:Rows,l:Law<Word<u32>>,src:Node,dst:Node,legs:Seq<Hop>,h:Word<u32>,s:K,r:Rule<K,u32>,n:nat)
    requires chain(t,src,dst,legs),active(s,r,h,legs),src.mass>0,src.mass==ap::whole(l,h),
        layout(t,l,src.id as nat,src.mass as nat,h,s,r,legs.len()+n),enough(l,h,legs.len()+n),
    ensures ({let target=history(h,legs);dst.mass>0 && dst.mass==ap::whole(l,target)
        && layout(t,l,dst.id as nat,dst.mass as nat,target,s,r,n) && enough(l,target,n)}),
    decreases legs.len(),
{
    if legs.len()>0 {
        let a=legs[0];let tail=legs.skip(1);let d=legs.len()+n;
        issued(t,l,a,h,s,r,d);shorter(l,h,a.x,d);survive(t,l,a.after,dst,tail,h.push(a.x),s,r,n);
    }
}
proof fn identity<K>(l:Law<Word<u32>>,h:Word<u32>,s:K,r:Rule<K,u32>,n:nat)
    ensures shared_next(l,l,s,r,h,n),decreases n,
{
    if n>0 {let ks=ap::branching::support(l,h);
        assert forall|i:int|0<=i<ks.len() implies match #[trigger]ks[i] {
            None=>true,Some(x)=>shared_next(l,l,s,r,h.push(x),(n-1) as nat),
        } by{if let Some(x)=ks[i]{identity(l,h.push(x),s,r,(n-1) as nat);}}}
}
pub proof fn conditional<K>(t:Rows,l:Law<Word<u32>>,src:Node,dst:Node,legs:Seq<Hop>,h:Word<u32>,s:K,r:Rule<K,u32>,
    future:Seq<bool>,f:TestCut<u32>)
    requires chain(t,src,dst,legs),active(s,r,h,legs),src.mass>0,src.mass==ap::whole(l,h),
        layout(t,l,src.id as nat,src.mass as nat,h,s,r,legs.len()+future.len()),enough(l,h,legs.len()+future.len()),
    ensures ({let target=history(h,legs);let mass=ap::whole(l,target);let expected=ap::left_vote(l,s,r,target,f);
        let joined=|j:nat|{let full=walk(t,src.id as nat,src.mass as nat,j,flips(legs)+future,s,r,cut(s,r,h));
            if target.is_prefix_of(full.cut.seen){score(full,f)}else{0nat}};
        &&& dst.mass==mass && mass>0
        &&& count(src.mass as nat,joined)==expected
        &&& count(dst.mass as nat,|k:nat|score(walk(t,dst.id as nat,dst.mass as nat,k,future,s,r,cut(s,r,target)),f))==expected
    }),
{
    let target=history(h,legs);let n=future.len();survive(t,l,src,dst,legs,h,s,r,n);identity(l,target,s,r,n);
    let c=cut(s,r,target);let v=|k:nat|score(walk(t,dst.id as nat,dst.mass as nat,k,future,s,r,c),f);
    online_law::execution_credit(t,l,dst.id as nat,dst.mass as nat,target,s,r,future,f);
    ap::branching::branching(l,l,target,s,r,1,1,n,f);posterior(t,src,dst,legs,v);
    let joined=|j:nat|{let full=walk(t,src.id as nat,src.mass as nat,j,flips(legs)+future,s,r,cut(s,r,h));
        if target.is_prefix_of(full.cut.seen){score(full,f)}else{0nat}};
    let selected=|j:nat|marked(descend(t,legs,j),v);
    assert forall|j:nat|j<src.mass implies #[trigger]joined(j)==selected(j) by {pathwise(t,src,dst,legs,h,s,r,j,future);}
    equal(src.mass as nat,joined,selected);
}
// Keep the original history/rule object when obtaining a fresh uniform local rank.
pub fn resume<K,R:PublicRule<K,u32>>(table:&[Vec<Band>],bound:u32,p:&Node,sample:u32,bits:&[bool],watch:&mut Watch<K,u32,R>)
    ->(out:Option<Counts>)
    requires bits.len()<=u32::MAX,forall|i:int|0<=i<table.len() ==> (#[trigger]table@[i]).len()<=bound,
    ensures final(watch).key()==old(watch).key(),final(watch).policy()==old(watch).policy(),
        ({let j=online_entropy::rank(0x100000000nat,p.mass as nat,sample as nat);
          match j {None=>out.is_none() && final(watch).view()==old(watch).view(),Some(k)=>{
            let q=walk(rows(table@),p.id as nat,p.mass as nat,k,bits@,old(watch).key(),old(watch).policy(),old(watch).view());
            out.is_some() && final(watch).view()==q.cut && out.unwrap().end==q.end && out.unwrap().queries==q.queries
                && out.unwrap().probes==q.probes}}}),
{
    let k=match online_prefix::initial(sample,p.mass){None=>return None,Some(v)=>v};
    Some(online_prefix::run(table,bound,p.id,p.mass,k,bits,watch))
}
}
}
