//! Reversible layout of every reserved word, including attempts after a decision.
use vstd::prelude::*;
use vstd::set_lib::lemma_map_size;
use crate::{count,interleaved as inter,joint_law as l,rank,selector,wide};
use confined_boundary::challenge_sampling as d;
use roster::workers as w;
verus! {
pub type Tape=Seq<(Seq<nat>,Seq<nat>)>;
pub open spec fn octets(s:Seq<nat>)->Seq<u8>{Seq::new(s.len(),|i:int|s[i] as u8)}
pub open spec fn symbols(s:Seq<u8>)->Seq<nat>{Seq::new(s.len(),|i:int|s[i] as nat)}
proof fn conversions(s:Seq<nat>,b:Seq<u8>)
    requires count::valid(256,s.len(),s),
    ensures symbols(octets(s))==s,octets(symbols(b))==b,count::valid(256,b.len(),symbols(b)),
{
    assert(symbols(octets(s)) =~= s);
    assert(octets(symbols(b)) =~= b);
}
pub open spec fn split_words(width:nat,n:nat,raw:Seq<nat>)->Seq<nat> decreases n {
    if n==0 {seq![]} else {seq![wide::value(octets(raw.take(width as int)))]+
        split_words(width,(n-1) as nat,raw.skip(width as int))}
}
pub open spec fn join_words(width:nat,t:Seq<nat>)->Seq<nat> decreases t.len() {
    if t.len()==0 {seq![]} else {symbols(rank::encoding(t[0],width))+join_words(width,t.skip(1))}
}
proof fn cut(s:Seq<nat>,n:nat)
    requires count::valid(256,s.len(),s),n<=s.len(),
    ensures count::valid(256,n,s.take(n as int)),count::valid(256,(s.len()-n) as nat,s.skip(n as int)),
            s.take(n as int)+s.skip(n as int)==s,
{
    assert forall|j:int|0<=j<s.skip(n as int).len() implies #[trigger] s.skip(n as int)[j]<256 by {
        assert(s.skip(n as int)[j]==s[n+j]);}
    assert(s.take(n as int)+s.skip(n as int) =~= s);
}
proof fn append(w:nat,x:Seq<nat>,y:Seq<nat>)
    requires count::valid(w,x.len(),x),count::valid(w,y.len(),y),
    ensures count::valid(w,x.len()+y.len(),x+y),(x+y).take(x.len() as int)==x,(x+y).skip(x.len() as int)==y,
{
    assert forall|j:int|0<=j<(x+y).len() implies #[trigger] (x+y)[j]<w by {
        if j<x.len() {assert((x+y)[j]==x[j]);} else {assert((x+y)[j]==y[j-x.len()]);}}
    assert((x+y).take(x.len() as int) =~= x);assert((x+y).skip(x.len() as int) =~= y);
}
proof fn length_step(width:nat,n:nat) requires n>0,
    ensures width*n==width+width*((n-1) as nat),
{assert(width*n==width+width*((n-1) as nat)) by(nonlinear_arith) requires n>0;}
pub proof fn read_back(width:nat,n:nat,raw:Seq<nat>)
    requires count::valid(256,width*n,raw),
    ensures count::valid(d::power(256,width),n,split_words(width,n,raw)),
        join_words(width,split_words(width,n,raw))==raw, decreases n,
{
    if n>0 {
        length_step(width,n);cut(raw,width);
        let a=raw.take(width as int);let b=raw.skip(width as int);
        read_back(width,(n-1) as nat,b);conversions(a,seq![]);rank::invert(octets(a));
        let v=wide::value(octets(a));let rest=split_words(width,(n-1) as nat,b);
        append(d::power(256,width),seq![v],rest);
        assert((seq![v]+rest)[0]==v);
    }else{assert(width*n==0) by(nonlinear_arith) requires n==0;assert(raw =~= Seq::empty());}
}
pub proof fn write_back(width:nat,t:Seq<nat>)
    requires count::valid(d::power(256,width),t.len(),t),
    ensures count::valid(256,width*t.len(),join_words(width,t)),
        split_words(width,t.len(),join_words(width,t))==t, decreases t.len(),
{
    if t.len()>0 {
        let rest=t.skip(1);
        assert forall|j:int|0<=j<rest.len() implies #[trigger] rest[j]<d::power(256,width) by {assert(rest[j]==t[j+1]);}
        write_back(width,rest);length_step(width,t.len());
        rank::permute(t[0],width);let b=rank::encoding(t[0],width);
        conversions(seq![],b);append(256,symbols(b),join_words(width,rest));
        assert(seq![t[0]]+rest =~= t);
    }
}
pub open spec fn size(q:l::Draw)->nat{q.bytes*q.attempts}
pub open spec fn bytes(n:nat,p:l::Plans)->nat decreases n {
    if n==0 {0} else {let i=(n-1) as nat;bytes(i,p)+size(p(i).context)+size(p(i).key)}
}
pub open spec fn valid(n:nat,p:l::Plans,t:Tape)->bool decreases n {
    t.len()==n && (n==0 || {let i=(n-1) as nat;let q=p(i);
        valid(i,p,t.drop_last()) && count::valid(l::space(q.context),q.context.attempts,t.last().0)
            && count::valid(l::space(q.key),q.key.attempts,t.last().1)})
}
pub open spec fn decode(n:nat,p:l::Plans,raw:Seq<nat>)->Tape decreases n {
    if n==0 {seq![]} else {
        let i=(n-1) as nat;let q=p(i);let middle=bytes(i,p) as int;
        let last=raw.skip(middle);let sep=size(q.context) as int;
        decode(i,p,raw.take(middle)).push((split_words(q.context.bytes,q.context.attempts,last.take(sep)),
            split_words(q.key.bytes,q.key.attempts,last.skip(sep))))
    }
}
pub open spec fn encode(n:nat,p:l::Plans,t:Tape)->Seq<nat> decreases n {
    if n==0 {seq![]} else {let i=(n-1) as nat;let q=p(i);
        encode(i,p,t.drop_last())+(join_words(q.context.bytes,t.last().0)+join_words(q.key.bytes,t.last().1))}
}
pub proof fn from_bytes(n:nat,p:l::Plans,s:Seq<nat>)
    requires count::valid(256,bytes(n,p),s),
    ensures valid(n,p,decode(n,p,s)),encode(n,p,decode(n,p,s))==s, decreases n,
{
    if n>0 {
        let i=(n-1) as nat;let q=p(i);let m=bytes(i,p);cut(s,m);
        let last=s.skip(m as int);let k=size(q.context);cut(last,k);
        from_bytes(i,p,s.take(m as int));
        read_back(q.context.bytes,q.context.attempts,last.take(k as int));
        read_back(q.key.bytes,q.key.attempts,last.skip(k as int));
        assert(decode(n,p,s).drop_last() =~= decode(i,p,s.take(m as int)));
    }else{assert(s =~= Seq::empty());}
}
pub proof fn from_ranks(n:nat,p:l::Plans,t:Tape)
    requires valid(n,p,t),
    ensures count::valid(256,bytes(n,p),encode(n,p,t)), decode(n,p,encode(n,p,t))==t, decreases n,
{
    if n>0 {
        let i=(n-1) as nat;let q=p(i);let v=encode(i,p,t.drop_last());
        from_ranks(i,p,t.drop_last());write_back(q.context.bytes,t.last().0);write_back(q.key.bytes,t.last().1);
        let x=join_words(q.context.bytes,t.last().0);let y=join_words(q.key.bytes,t.last().1);
        append(256,x,y);append(256,v,x+y);
        assert(t.drop_last().push(t.last()) =~= t);
    }else{assert(t =~= Seq::empty());}
}
pub open spec fn support(n:nat,p:l::Plans)->Set<Tape>{
    count::space(256,bytes(n,p)).map(|s:Seq<nat>|decode(n,p,s))
}
pub proof fn membership(n:nat,p:l::Plans,t:Tape)
    ensures support(n,p).contains(t)==valid(n,p,t),
{
    let a=count::space(256,bytes(n,p));let f=|s:Seq<nat>|decode(n,p,s);
    a.lemma_map_contains(f,t);
    if a.map(f).contains(t){let s=choose|s:Seq<nat>|a.contains(s)&&f(s)==t;
        count::support(256,bytes(n,p),s);from_bytes(n,p,s);}
    if valid(n,p,t) {let s=encode(n,p,t);from_ranks(n,p,t);count::support(256,bytes(n,p),s);assert(a.contains(s));}
}
// A stopped scheduler leaves unused cells in its suffix. Count every complete tape.
pub proof fn law(n:nat,p:l::Plans,next:inter::Next,h:inter::History,labels:Seq<nat>,vote:spec_fn(Tape)->bool)
    requires labels.len()==bytes(n,p),
    ensures count::accepts(256,labels.len(),|s:Seq<nat>|vote(decode(n,p,inter::reserve(next,h,labels,s))))==
        support(n,p).filter(vote).len(),
{
    let m=labels.len();let pack=|s:Seq<nat>|decode(n,p,s);let test=|s:Seq<nat>|vote(pack(s));
    inter::full_law(256,next,h,labels,test);
    let a=count::space(256,m).filter(test);let b=support(n,p).filter(vote);
    assert forall|s:Seq<nat>,t:Seq<nat>|a.contains(s)&&a.contains(t)&&#[trigger] pack(s)==#[trigger] pack(t)
        implies s==t by {count::support(256,m,s);count::support(256,m,t);from_bytes(n,p,s);from_bytes(n,p,t);}
    assert(a.map(pack) =~= b) by {
        assert forall|t:Tape| a.map(pack).contains(t)==b.contains(t) by {
            membership(n,p,t);a.lemma_map_contains(pack,t);
            if a.map(pack).contains(t) {let s=choose|s:Seq<nat>|a.contains(s) && pack(s)==t;
                count::support(256,m,s);from_bytes(n,p,s);
            } else if b.contains(t) {let s=encode(n,p,t);from_ranks(n,p,t);count::support(256,m,s);assert(a.contains(s));}
        }
    }
    lemma_map_size(a,b,pack);
    assert((|s:Seq<nat>|test(inter::reserve(next,h,labels,s))) =~= (|s:Seq<nat>|vote(decode(n,p,inter::reserve(next,h,labels,s)))));
}
pub open spec fn flatten(t:Seq<Vec<u8>>)->Seq<nat> decreases t.len(){
    if t.len()==0 {seq![]} else {symbols(t[0]@)+flatten(t.skip(1))}
}
pub proof fn selector_words(width:nat,t:Seq<Vec<u8>>)
    requires forall|i:int|0<=i<t.len() ==> #[trigger] t[i].len()==width,
    ensures count::valid(256,width*t.len(),flatten(t)),split_words(width,t.len(),flatten(t))==selector::words(t),
    decreases t.len(),
{
    if t.len()>0 {let tail=t.skip(1);
        assert forall|i:int|0<=i<tail.len() implies #[trigger] tail[i].len()==width by {assert(tail[i]==t[i+1]);}
        assert(t[0].len()==width);selector_words(width,tail);let b=t[0]@;conversions(seq![],b);append(256,symbols(b),flatten(tail));
        length_step(width,t.len());assert(seq![wide::value(b)]+selector::words(tail) =~= selector::words(t));
    }else{assert(width*t.len()==0) by(nonlinear_arith) requires t.len()==0;assert(selector::words(t) =~= Seq::empty());}
}
// The same index and row selected by the checked executable draw on these bytes.
pub fn select<X>(weights:&[Vec<u8>],tape:&[Vec<u8>],Ghost(law):Ghost<crate::application::Law<X>>,
    Ghost(width):Ghost<nat>)->(out:Option<(usize,usize)>)
    requires selector::encoded(weights@,law,tape@),
        forall|i:int|0<=i<tape.len() ==> #[trigger] tape@[i].len()==width,
    ensures ({let t=split_words(width,tape.len() as nat,flatten(tape@));match out {
        Some((k,j)) => k<tape.len() && j<law.len() && l::first(crate::sampler::mass(law),t)==Some(t[k as int])
            && crate::sampler::draw(law,t[k as int])==Some(law[j as int].0),
        None=>l::first(crate::sampler::mass(law),t).is_none(),
    }}),
{
    proof{selector_words(width,tape@);}
    selector::draw::<X>(weights,tape,Ghost(law))
}
proof fn sum_power(a:nat,b:nat)
    ensures count::width(256,a+b)==count::width(256,a)*count::width(256,b), decreases b,
{
    if b>0{sum_power(a,(b-1) as nat);assert((a+b-1) as nat==a+((b-1) as nat));
        assert(count::width(256,a+b)==count::width(256,(a+b-1) as nat)*256);
        assert(count::width(256,a)*count::width(256,(b-1) as nat)*256
            ==count::width(256,a)*(count::width(256,(b-1) as nat)*256)) by(nonlinear_arith);
        assert(count::width(256,b)==count::width(256,(b-1) as nat)*256);
        assert(count::width(256,a+b)==count::width(256,a)*count::width(256,b));
    }else {assert(count::width(256,b)==1);
        assert(count::width(256,a)*count::width(256,b)==count::width(256,a)) by(nonlinear_arith)
            requires count::width(256,b)==1;}
}
proof fn digit_width(a:nat) ensures count::width(256,a)==d::power(256,a), decreases a,{
    if a>0{digit_width((a-1) as nat);}
}
proof fn repeated(a:nat,k:nat)
    ensures count::width(256,a*k)==l::power(d::power(256,a),k), decreases k,
{
    if k>0 {let j=(k-1) as nat;length_step(a,k);repeated(a,j);sum_power(a,a*j);digit_width(a);}
    else{assert(a*k==0) by(nonlinear_arith) requires k==0;}
}
pub proof fn denominator(ws:w::Workers,p:l::Plans)
    ensures count::width(256,bytes(ws.len(),p))==l::all(ws,p),
        count::space(256,bytes(ws.len(),p)).len()==l::all(ws,p), decreases ws.len(),
{
    count::population(256,bytes(ws.len(),p));
    if ws.len()>0{let i=(ws.len()-1) as nat;let q=p(i);let m=bytes(i,p);denominator(ws.drop_last(),p);
        repeated(q.context.bytes,q.context.attempts);repeated(q.key.bytes,q.key.attempts);
        sum_power(m,size(q.context));sum_power(m+size(q.context),size(q.key));
        let x=count::width(256,m);let y=l::total(q.context);let z=l::total(q.key);
        assert(x*y*z==x*(y*z)) by(nonlinear_arith);
    }
}

}
