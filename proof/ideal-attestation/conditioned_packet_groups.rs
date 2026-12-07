pub mod public_fibers {
use super::*;
use device_prefix::endpoints::End;
verus! {
pub struct Fiber<S,V> {pub history:Seq<V>,pub rows:Law<End<S,V>>}
impl<S,V> Fiber<S,V>{
    pub open spec fn homogeneous(self)->bool{
        forall|i:int|0<=i<self.rows.len() ==> (#[trigger]self.rows[i]).0.1==self.history
    }
}
pub open spec fn labels<S,V>(b:Seq<Fiber<S,V>>)->Set<Seq<V>> decreases b.len() {
    if b.len()==0{Set::empty()}else{labels(b.drop_last()).insert(b.last().history)}
}
pub open spec fn valid<S,V>(b:Seq<Fiber<S,V>>)->bool decreases b.len(){
    b.len()==0 || (valid(b.drop_last()) && !labels(b.drop_last()).contains(b.last().history) && b.last().homogeneous())
}
pub open spec fn insert<S,V>(b:Seq<Fiber<S,V>>,t:(End<S,V>,nat))->Seq<Fiber<S,V>> decreases b.len(){
    if b.len()==0 {seq![Fiber{history:t.0.1,rows:seq![t]}]}
    else {let old=b.last();let tail=b.drop_last();
        if old.history==t.0.1 {tail.push(Fiber{history:old.history,rows:old.rows.push(t)})}
        else {insert(tail,t).push(old)}
    }
}
pub open spec fn group<S,V>(rows:Law<End<S,V>>)->Seq<Fiber<S,V>> decreases rows.len(){
    if rows.len()==0 {Seq::empty()}else{insert(group(rows.drop_last()),rows.last())}
}
pub open spec fn sum<X>(xs:Seq<X>,f:spec_fn(X)->nat)->nat decreases xs.len(){
    if xs.len()==0{0}else{sum(xs.drop_last(),f)+f(xs.last())}
}
pub proof fn sum_push<X>(xs:Seq<X>,x:X,f:spec_fn(X)->nat)
    ensures sum(xs.push(x),f)==sum(xs,f)+f(x),
{assert(xs.push(x).drop_last() =~=xs);}
proof fn label_push<S,V>(b:Seq<Fiber<S,V>>,x:Fiber<S,V>)
    ensures labels(b.push(x))==labels(b).insert(x.history),
        valid(b) && !labels(b).contains(x.history) && x.homogeneous() ==> valid(b.push(x)),
{assert(b.push(x).drop_last() =~=b);}
proof fn append_row<S,V>(b:Seq<Fiber<S,V>>,t:(End<S,V>,nat),f:spec_fn(End<S,V>)->nat)
    requires valid(b),
    ensures valid(insert(b,t)),labels(insert(b,t))==labels(b).insert(t.0.1),
        sum(insert(b,t),|q:Fiber<S,V>|expectation(q.rows,f))==sum(b,|q:Fiber<S,V>|expectation(q.rows,f))+t.1*f(t.0),
    decreases b.len(),
{
    let key=t.0.1;let v=|q:Fiber<S,V>|expectation(q.rows,f);
    if b.len()==0{
        let item=Fiber{history:key,rows:seq![t]};let empty=Seq::<Fiber<S,V>>::empty();
        let row=seq![t];assert(row.drop_last().len()==0);assert(row.last()==t);
        reveal_with_fuel(expectation,2);
        assert forall|i:int|0<=i<row.len() implies (#[trigger]row[i]).0.1==key by {assert(i==0);}
        label_push(empty,item);sum_push(empty,item,v);
    }else{
        let tail=b.drop_last();let old=b.last();assert(b =~= tail.push(old));label_push(tail,old);sum_push(tail,old,v);
        if old.history==key {
            let rs=old.rows.push(t);let item=Fiber{history:key,rows:rs};
            assert forall|i:int|0<=i<rs.len() implies (#[trigger]rs[i]).0.1==key by {
                if i<old.rows.len(){assert(rs[i]==old.rows[i]);}
            }
            assert(rs.drop_last() =~= old.rows);label_push(tail,item);sum_push(tail,item,v);
            assert(labels(b).insert(key) =~=labels(b));
        }else{
            append_row(tail,t,f);let changed=insert(tail,t);label_push(changed,old);sum_push(changed,old,v);
            assert(labels(changed).insert(old.history) =~= labels(b).insert(key));
        }
    }
}
pub proof fn partition<S,V>(rs:Law<End<S,V>>,f:spec_fn(End<S,V>)->nat)
    ensures valid(group(rs)),sum(group(rs),|q:Fiber<S,V>|expectation(q.rows,f))==expectation(rs,f),
    decreases rs.len(),
{
    if rs.len()>0{
        let p=rs.drop_last();partition(p,f);append_row(group(p),rs.last(),f);
    }
}
pub proof fn member<S,V>(xs:Seq<Fiber<S,V>>,i:int)
    requires valid(xs),0<=i<xs.len(),
    ensures xs[i].homogeneous(),labels(xs).contains(xs[i].history),
    decreases xs.len(),
{
    if i+1==xs.len(){assert(xs[i]==xs.last());}else{assert(xs[i]==xs.drop_last()[i]);member(xs.drop_last(),i);}
}
pub proof fn distinct<S,V>(xs:Seq<Fiber<S,V>>,i:int,j:int)
    requires valid(xs),0<=i<j<xs.len(),
    ensures xs[i].history!=xs[j].history,
    decreases xs.len(),
{
    let p=xs.drop_last();assert(xs[i]==p[i]);
    if j+1==xs.len(){member(p,i);assert(xs[j]==xs.last());}else{assert(xs[j]==p[j]);distinct(p,i,j);}
}
pub proof fn agree<X>(rows:Law<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat)
    requires forall|i:int|0<=i<rows.len() ==> #[trigger]f(rows[i].0)==g(rows[i].0),
    ensures expectation(rows,f)==expectation(rows,g),
    decreases rows.len(),
{
    if rows.len()>0{
        let p=rows.drop_last();let (x,w)=rows.last();
        assert forall|i:int|0<=i<p.len() implies #[trigger]f(p[i].0)==g(p[i].0) by{assert(p[i]==rows[i]);}
        agree(p,f,g);assert(rows[rows.len()-1]==(x,w));assert(f(x)==g(x));
    }
}
pub proof fn add_le<X>(xs:Seq<X>,f:spec_fn(X)->nat,g:spec_fn(X)->nat,c:spec_fn(X)->nat)
    requires forall|i:int|0<=i<xs.len() ==> #[trigger]f(xs[i])<=g(xs[i])+c(xs[i]),
    ensures sum(xs,f)<=sum(xs,g)+sum(xs,c),
    decreases xs.len(),
{
    if xs.len()>0{
        let p=xs.drop_last();let x=xs.last();assert(xs[xs.len()-1]==x);assert(f(x)<=g(x)+c(x));
        assert forall|i:int|0<=i<p.len() implies #[trigger]f(p[i])<=g(p[i])+c(p[i]) by {assert(p[i]==xs[i]);}
        add_le(p,f,g,c);
    }
}
}
}
