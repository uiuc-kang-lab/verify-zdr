//! Necessary guest work for matching count histories at a sequence of host PMU cuts.
use super::*;
use vstd::prelude::*;
verus! {
pub open spec fn chain(x:Seq<Capture>)->bool decreases x.len() {
    x.len()>0 && valid(x.last()) && (x.len()==1 || {
        let pre=x.drop_last();let a=pre.last();let b=x.last();
        &&& chain(pre) && a.runs==b.runs && a.d==b.d && a.h==b.h
        &&& a.terminal==b.terminal && a.end==b.begin && a.close==b.open
    })
}
pub open spec fn span(x:Seq<Capture>)->nat {
    let end=x.last();let runs=end.runs.subrange(x.first().begin,end.end);
    domain(end.d.service,runs)+domain(end.d.recipient,runs)
}
// Minimum work in arm b required to offset a's excess host work in each pair.
pub open spec fn excess(a:Capture,b:Capture)->nat {
    let lo=host_bounds(a).low;let hi=host_bounds(b).high;
    if lo>hi {(lo-hi) as nat} else {0}
}
pub open spec fn needed(a:Seq<Capture>,b:Seq<Capture>)->nat decreases a.len() {
    if a.len()==0 || b.len()==0 {0} else {
        needed(a.drop_last(),b.drop_last())+excess(a.last(),b.last())
    }
}
proof fn add(id:nat,x:Seq<Run>,y:Seq<Run>)
    ensures domain(id,x+y)==domain(id,x)+domain(id,y),
    decreases y.len(),
{
    if y.len()>0 {
        assert((x+y).drop_last() =~= x+y.drop_last());assert((x+y).last()==y.last());
        add(id,x,y.drop_last());
    } else {assert(x+y =~= x);}
}
proof fn append(x:Seq<Capture>)
    requires chain(x),
    ensures 0<=x.first().begin<=x.last().end,
        span(x)==guests(x.last())+(if x.len()==1 {0nat} else {span(x.drop_last())}),
    decreases x.len(),
{
    if x.len()==1 {assert(x.first()==x.last());}
    else {
        let pre=x.drop_last();let z=x.last();
        assert(pre.first()==x.first());append(pre);
        let a=z.runs.subrange(x.first().begin,z.begin);let b=z.runs.subrange(z.begin,z.end);
        assert(z.runs.subrange(x.first().begin,z.end) =~= a+b);
        add(z.d.service,a,b);add(z.d.recipient,a,b);
    }
}
pub proof fn matched(a:Seq<Capture>,b:Seq<Capture>)
    requires chain(a),chain(b),a.len()==b.len(),
        forall|i:int| 0<=i<a.len() ==> total(#[trigger] a[i])==total(#[trigger] b[i]),
    ensures needed(a,b)<=span(b),needed(b,a)<=span(a),
    decreases a.len(),
{
    let k=a.len()-1;
    assert(a.last()==a[k] && b.last()==b[k]);
    paired(a.last(),b.last());append(a);append(b);
    assert(total(a[k])==total(b[k]));
    let la=a.last();let lb=b.last();
    assert(excess(la,lb)<=guests(lb));
    assert(excess(lb,la)<=guests(la));
    if a.len()>1 {
        let x=a.drop_last();let y=b.drop_last();
        assert forall|i:int| 0<=i<x.len() implies total(#[trigger] x[i])==total(#[trigger] y[i]) by {
            assert(x[i]==a[i] && y[i]==b[i]);
        }
        matched(x,y);
    } else {
        assert(a.drop_last().len()==0 && b.drop_last().len()==0);
        assert(needed(a.drop_last(),b.drop_last())==0 && needed(b.drop_last(),a.drop_last())==0);
    }
}
}
