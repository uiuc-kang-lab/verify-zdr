// Upper bounds on matched open and stopped mass from the complete public endpoint laws.
pub mod measured_history_overlap {
use vstd::prelude::*;
use crate::finite_oracle::{self,Law,expectation,weight};
use crate::device_prefix::{Own,normalized,projects,endpoints::{self,End,Prefix}};
verus! {

pub type Keys<V>=Seq<Seq<V>>;
pub type Select<V>=spec_fn(Seq<V>)->bool;
pub open spec fn count<S,V>(rows:Law<End<S,V>>,history:Seq<V>)->nat {
    expectation(rows,|e:End<S,V>|if e.1==history{1nat}else{0nat})
}
pub open spec fn pay<S,V>(pass:Select<V>)->spec_fn(End<S,V>)->nat{|e:End<S,V>|if pass(e.1){1nat}else{0nat}}
pub open spec fn missing<V>(ks:Keys<V>)->Select<V>{|h:Seq<V>|!ks.contains(h)}
pub open spec fn inside<V>(ks:Keys<V>,pass:Select<V>)->Select<V>{|h:Seq<V>|pass(h) && ks.contains(h)}
pub open spec fn total_where<S,V>(rows:Law<End<S,V>>,pass:Select<V>)->nat {expectation(rows,pay(pass))}
pub open spec fn support<S,V>(rows:Law<End<S,V>>)->Keys<V> decreases rows.len(){
    if rows.len()==0{Seq::empty()}else{let ks=support(rows.drop_last());let k=rows.last().0.1;
        if ks.contains(k){ks}else{ks.push(k)}}
}
pub open spec fn covers<S,V>(rows:Law<End<S,V>>,ks:Keys<V>)->bool{
    forall|i:int|0<=i<rows.len() && (#[trigger] rows[i]).1>0 ==> ks.contains(rows[i].0.1)
}
pub proof fn supported<S,V>(rows:Law<End<S,V>>)
    ensures covers(rows,support(rows)),support(rows).no_duplicates(),
        forall|i:int|0<=i<rows.len() ==> support(rows).contains((#[trigger] rows[i]).0.1),
    decreases rows.len(),
{
    if rows.len()==0{return;}
    let prev=rows.drop_last();let before=support(prev);let ks=support(rows);let key=rows.last().0.1;
    supported(prev);
    if !before.contains(key){
        assert forall|i:int,j:int|0<=i<j<ks.len() implies (#[trigger]ks[i])!=(#[trigger]ks[j]) by{
            if j==before.len(){assert(before.contains(ks[i]));}else{assert(ks[i]==before[i] && ks[j]==before[j]);}
        }
    }
    assert forall|i:int|0<=i<rows.len() implies ks.contains((#[trigger]rows[i]).0.1) by{
        let h=rows[i].0.1;
        if i<prev.len(){
            assert(rows[i]==prev[i]);assert(before.contains(h));
            let j=choose|j:int|0<=j<before.len() && before[j]==h;assert(ks[j]==h);
        }else if !before.contains(key){assert(ks[before.len() as int]==h);}
    }
}
pub open spec fn overlap<S,V>(left:Law<End<S,V>>,right:Law<End<S,V>>,ks:Keys<V>,pass:Select<V>)->nat decreases ks.len(){
    if ks.len()==0{0}else{
        let k=ks.last();let l=count(left,k);let r=count(right,k);
        overlap(left,right,ks.drop_last(),pass)+if pass(k){if l<=r{l}else{r}}else{0nat}
    }
}
pub open spec fn per_history<S,V>(rows:Law<End<S,V>>,ks:Keys<V>,pass:Select<V>)->nat decreases ks.len(){
    if ks.len()==0{0}else{let k=ks.last();per_history(rows,ks.drop_last(),pass)+if pass(k){count(rows,k)}else{0nat}}
}
proof fn agree<S,V>(rows:Law<End<S,V>>,f:spec_fn(End<S,V>)->nat,g:spec_fn(End<S,V>)->nat)
    requires forall|i:int|0<=i<rows.len() && (#[trigger]rows[i]).1>0 ==> f(rows[i].0)==g(rows[i].0),
    ensures expectation(rows,f)==expectation(rows,g),decreases rows.len(),
{if rows.len()>0{let prev=rows.drop_last();
    assert forall|i:int|0<=i<prev.len() && (#[trigger]prev[i]).1>0 implies f(prev[i].0)==g(prev[i].0) by{assert(prev[i]==rows[i]);}
    agree(prev,f,g);let(x,w)=rows.last();if w>0{assert(f(x)==g(x));}else{assert(w*f(x)==w*g(x)) by(nonlinear_arith) requires w==0;}}}
proof fn no_missing<S,V>(rows:Law<End<S,V>>,ks:Keys<V>)
    requires covers(rows,ks),
    ensures total_where(rows,missing(ks))==0,
{
    let out=pay::<S,V>(missing(ks));let zero=|_:End<S,V>|0nat;
    assert forall|i:int|0<=i<rows.len() && (#[trigger] rows[i]).1>0 implies out(rows[i].0)==zero(rows[i].0) by{assert(ks.contains(rows[i].0.1));}
    agree(rows,out,zero);finite_oracle::constant(rows,zero,0);
}
// Partition any finite law over the listed distinct cells. Unlisted cells contribute nothing.
pub proof fn group<S,V>(rows:Law<End<S,V>>,ks:Keys<V>,pass:Select<V>)
    requires ks.no_duplicates(),
    ensures per_history(rows,ks,pass)==total_where(rows,inside(ks,pass)),
    decreases ks.len(),
{
    let listed=pay::<S,V>(inside(ks,pass));
    if ks.len()==0{finite_oracle::constant(rows,listed,0);return;}
    let a=ks.drop_last();let k=ks.last();
    assert(a.no_duplicates());assert(!a.contains(k)) by{
        if a.contains(k){let i=choose|i:int|0<=i<a.len() && a[i]==k;
            assert(ks[i]==ks[ks.len()-1]);}}
    group(rows,a,pass);
    let b=pay::<S,V>(inside(a,pass));
    let c=|e:End<S,V>|if pass(k) && e.1==k{1nat}else{0nat};
    assert forall|e:End<S,V>|#[trigger] listed(e)==b(e)+c(e) by{
        if ks.contains(e.1){let j=choose|j:int|0<=j<ks.len() && ks[j]==e.1;
            if j<a.len(){assert(a[j]==e.1);assert(a.contains(e.1));}}
        if a.contains(e.1){let j=choose|j:int|0<=j<a.len() && a[j]==e.1;assert(ks[j]==e.1);assert(ks.contains(e.1));}
        if e.1==k{assert(ks[ks.len()-1]==e.1);assert(ks.contains(e.1));}
    }
    endpoints::add(rows,b,c);finite_oracle::agree(rows,listed,|e:End<S,V>|b(e)+c(e));
    if pass(k){assert(c =~= (|e:End<S,V>|if e.1==k{1nat}else{0nat}));}
    else{finite_oracle::constant(rows,c,0);}
}
proof fn no_tail<S,V>(rows:Law<End<S,V>>,ks:Keys<V>,pass:Select<V>)
    requires total_where(rows,missing(ks))==0,ks.no_duplicates(),
    ensures per_history(rows,ks,pass)==total_where(rows,pass),
    decreases rows.len(),
{
    let f=pay::<S,V>(missing(ks));
    let listed=pay::<S,V>(inside(ks,pass));
    let all=pay::<S,V>(pass);
    group(rows,ks,pass);
    if rows.len()>0{
        let a=rows.drop_last();let (e,w)=rows.last();
        assert(expectation(a,f)==0);no_tail(a,ks,pass);group(a,ks,pass);
        if !ks.contains(e.1){assert(w==0);}
        assert(w*listed(e)==w*all(e));
    }
}
proof fn sum_bound<S,V>(matched:Law<End<S,V>>,left:Law<End<S,V>>,right:Law<End<S,V>>,ks:Keys<V>,pass:Select<V>)
    requires forall|k:Seq<V>|#[trigger] count(matched,k)<=count(left,k) && count(matched,k)<=count(right,k),
    ensures per_history(matched,ks,pass)<=overlap(left,right,ks,pass),
        overlap(left,right,ks,pass)<=per_history(left,ks,pass),
        overlap(left,right,ks,pass)<=per_history(right,ks,pass),
    decreases ks.len(),
{if ks.len()>0{sum_bound(matched,left,right,ks.drop_last(),pass);let k=ks.last();assert(count(matched,k)<=count(left,k));}}

// The key list may include extra labels and omit zero-mass labels. It covers every positive row.
pub proof fn listed<S,V,A>(p:Prefix<S,V,A>,dev:Own<S,A,V>,reference:Own<S,A,V>,ks:Keys<V>)
    requires normalized(p.kernel,p.width),projects(p.kernel,dev,true),projects(p.kernel,reference,false),
        ks.no_duplicates(),covers(p.actual(dev),ks),covers(p.actual(reference),ks),
    ensures ({let l=p.actual(dev);let r=p.actual(reference);let open=p.handoff;let shut=|h:Seq<V>|!open(h);
        let a=overlap(l,r,ks,open);let b=overlap(l,r,ks,shut);
        &&& weight(l)==p.total() && weight(r)==p.total()
        &&& weight(p.setup())<=a && p.stopped()<=b
        &&& a+b<=p.total() && p.total()<=p.bad()+a+b
        &&& per_history(l,ks,open)==total_where(l,open) && per_history(l,ks,shut)==total_where(l,shut)
        &&& per_history(r,ks,open)==total_where(r,open) && per_history(r,ks,shut)==total_where(r,shut)
    }),
{
    let l=p.actual(dev);let r=p.actual(reference);let rows=p.leaves();
    let open=p.handoff;let shut=|h:Seq<V>|!open(h);
    let outside=pay::<S,V>(missing(ks));
    no_missing(l,ks);no_missing(r,ks);
    p.mixture(dev,true,outside,1);p.actual_value(dev,outside);
    assert(expectation(rows,outside)==0);
    assert forall|k:Seq<V>|#[trigger]count(rows,k)<=count(l,k) && count(rows,k)<=count(r,k) by{
        let f=|e:End<S,V>|if e.1==k{1nat}else{0nat};
        p.mixture(dev,true,f,1);p.actual_value(dev,f);p.mixture(reference,false,f,1);p.actual_value(reference,f);
    }
    no_tail(rows,ks,open);no_tail(rows,ks,shut);no_tail(l,ks,open);no_tail(l,ks,shut);no_tail(r,ks,open);no_tail(r,ks,shut);
    sum_bound(rows,l,r,ks,open);sum_bound(rows,l,r,ks,shut);
    let one=|_:End<S,V>|1nat;let yes=|e:End<S,V>|if open(e.1){1nat}else{0nat};let no=|e:End<S,V>|if open(e.1){0nat}else{1nat};
    p.routed(one);finite_oracle::constant(p.setup(),one,1);
    assert(yes =~= (|e:End<S,V>|if open(e.1){one(e)}else{0nat}));
    assert(no =~= pay::<S,V>(shut));assert(yes =~= pay::<S,V>(open));
    p.partition();p.actual_weight(dev,true);p.actual_weight(reference,false);
    endpoints::add(l,yes,no);finite_oracle::constant(l,|e:End<S,V>|yes(e)+no(e),1);
}
// A concrete partition can always be computed from the two measured endpoint tables.
pub proof fn measured<S,V,A>(p:Prefix<S,V,A>,dev:Own<S,A,V>,reference:Own<S,A,V>)
    requires normalized(p.kernel,p.width),projects(p.kernel,dev,true),projects(p.kernel,reference,false),
    ensures ({let l=p.actual(dev);let r=p.actual(reference);let ks=support(l+r);let a=overlap(l,r,ks,p.handoff);
        let b=overlap(l,r,ks,|h:Seq<V>|!(p.handoff)(h));
        &&& ks.no_duplicates() && covers(l,ks) && covers(r,ks)
        &&& weight(p.setup())<=a && p.stopped()<=b
        &&& weight(p.setup())+p.stopped()+p.bad()==p.total()
        &&& a+b<=p.total() && p.total()<=p.bad()+a+b
    }),
{
    let l=p.actual(dev);let r=p.actual(reference);let ks=support(l+r);supported(l+r);
    assert forall|i:int|0<=i<l.len() && (#[trigger]l[i]).1>0 implies ks.contains(l[i].0.1) by{assert((l+r)[i]==l[i]);}
    assert forall|i:int|0<=i<r.len() && (#[trigger]r[i]).1>0 implies ks.contains(r[i].0.1) by{assert((l+r)[l.len() as int+i]==r[i]);}
    listed(p,dev,reference,ks);p.partition();
    let one=|_:End<S,V>|1nat;p.mixture(dev,true,one,1);
}
pub type Table<V>=Law<Seq<V>>;
pub open spec fn table<S,V>(rows:Law<End<S,V>>)->Table<V>{rows.map(|_:int,row:(End<S,V>,nat)|(row.0.1,row.1))}
pub open spec fn amount<V>(t:Table<V>,h:Seq<V>)->nat{expectation(t,|k:Seq<V>|if k==h{1nat}else{0nat})}
pub open spec fn represents<S,V>(xs:Law<End<S,V>>,t:Table<V>)->bool{
    forall|h:Seq<V>|#[trigger] amount(t,h)==count(xs,h)
}
pub proof fn project_cell<S,V>(xs:Law<End<S,V>>,h:Seq<V>)
    ensures amount(table(xs),h)==count(xs,h),decreases xs.len(),
{
    if xs.len()>0{let prev=xs.drop_last();project_cell(prev,h);let t=table(xs);
        assert(t.drop_last() =~= table(prev));assert(t.last()==(xs.last().0.1,xs.last().1));}
}
pub proof fn export_table<S,V>(xs:Law<End<S,V>>) ensures represents(xs,table(xs)),
{assert forall|h:Seq<V>|#[trigger] amount(table(xs),h)==count(xs,h) by{project_cell(xs,h);}}
pub open spec fn common<V>(l:Table<V>,r:Table<V>,ks:Keys<V>,pass:Select<V>)->nat decreases ks.len(){
    if ks.len()==0{0}else{let k=ks.last();let a=amount(l,k);let b=amount(r,k);
        common(l,r,ks.drop_last(),pass)+if pass(k){if a<=b{a}else{b}}else{0nat}}
}
proof fn same_sum<S,V>(l:Law<End<S,V>>,r:Law<End<S,V>>,a:Table<V>,b:Table<V>,ks:Keys<V>,pass:Select<V>)
    requires represents(l,a),represents(r,b),
    ensures common(a,b,ks,pass)==overlap(l,r,ks,pass),decreases ks.len(),
{
    if ks.len()>0{same_sum(l,r,a,b,ks.drop_last(),pass);let k=ks.last();assert(amount(a,k)==count(l,k));assert(amount(b,k)==count(r,k));}
}
proof fn row_lower<S,V>(rows:Law<End<S,V>>,i:int)
    requires 0<=i<rows.len(),
    ensures rows[i].1<=count(rows,rows[i].0.1),decreases rows.len(),
{
    let prev=rows.drop_last();let h=rows[i].0.1;let f=|e:End<S,V>|if e.1==h{1nat}else{0nat};
    if i<prev.len(){assert(prev[i]==rows[i]);row_lower(prev,i);}
    else{assert(rows[i]==rows.last());assert(f(rows.last().0)==1);}
}
pub open spec fn contains_positive<V>(ks:Keys<V>,t:Table<V>)->bool{
    forall|h:Seq<V>|#[trigger] amount(t,h)>0 ==> ks.contains(h)
}
proof fn covered_table<S,V>(rows:Law<End<S,V>>,t:Table<V>,ks:Keys<V>)
    requires represents(rows,t),contains_positive(ks,t),
    ensures covers(rows,ks),
{
    assert forall|i:int|0<=i<rows.len() && (#[trigger]rows[i]).1>0 implies ks.contains(rows[i].0.1) by{
        let h=rows[i].0.1;row_lower(rows,i);assert(amount(t,h)==count(rows,h));}
}
// Public tables can combine repeated rows, omit zeros or use a different ordering.
pub proof fn tables<S,V,A>(p:Prefix<S,V,A>,dev:Own<S,A,V>,reference:Own<S,A,V>,ks:Keys<V>,a:Table<V>,b:Table<V>)
    requires normalized(p.kernel,p.width),projects(p.kernel,dev,true),projects(p.kernel,reference,false),
        ks.no_duplicates(),contains_positive(ks,a),contains_positive(ks,b),
        represents(p.actual(dev),a),represents(p.actual(reference),b),
    ensures ({let yes=common(a,b,ks,p.handoff);let no=common(a,b,ks,|h:Seq<V>|!(p.handoff)(h));
        &&& weight(p.setup())<=yes && p.stopped()<=no
        &&& yes+no<=p.total() && p.total()<=p.bad()+yes+no
        &&& weight(p.setup())+p.stopped()+p.bad()==p.total()
    }),
{
    let l=p.actual(dev);let r=p.actual(reference);covered_table(l,a,ks);covered_table(r,b,ks);listed(p,dev,reference,ks);
    same_sum(l,r,a,b,ks,p.handoff);same_sum(l,r,a,b,ks,|h:Seq<V>|!(p.handoff)(h));
    measured(p,dev,reference);
}
}
}
