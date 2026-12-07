use vstd::prelude::*;
use crate::{finite,reduction::Point};
verus! {
/// Each distinct public oracle input receives the next fresh tape word.
/// slot returns the first occurrence, including this query itself if it is new.
pub open spec fn slot(log:Seq<Point>,i:int)->nat
    decreases i,
{if 0<=i<log.len() && log.take(i).contains(log[i]) {
    let j=choose|j:int|0<=j<i && log[j]==log[i];slot(log,j)
} else {fresh(log,i as nat)}}
pub open spec fn fresh(log:Seq<Point>,k:nat)->nat
    decreases k,
{if k==0 {0} else {fresh(log,(k-1) as nat)+if log.take(k-1).contains(log[k-1]) {0nat} else {1nat}}}
proof fn unique(log:Seq<Point>,i:int,j:int)
    requires 0<=i<log.len(),0<=j<log.len(),
    ensures (slot(log,i)==slot(log,j))==(log[i]==log[j]),
    decreases i+j,
{
    if log.take(i).contains(log[i]) {
        let h=choose|h:int|0<=h<i && log[h]==log[i];unique(log,h,j);
    } else if log.take(j).contains(log[j]) {
        let h=choose|h:int|0<=h<j && log[h]==log[j];unique(log,i,h);
    } else if i<j {
        monotone(log,(i+1) as nat,j as nat);
        assert(log.take(j)[i]==log[i]);
    } else if j<i {
        monotone(log,(j+1) as nat,i as nat);
        assert(log.take(i)[j]==log[j]);
    }
}
proof fn monotone(log:Seq<Point>,a:nat,b:nat)
    requires a<=b<=log.len(),
    ensures fresh(log,a)<=fresh(log,b), fresh(log,b)<=b,
    decreases b,
{
    if b>0 {if a<b {monotone(log,a,(b-1) as nat);} else {monotone(log,0,(b-1) as nat);}}
}
proof fn issued(log:Seq<Point>,i:int)
    requires 0<=i<log.len(),
    ensures slot(log,i)<fresh(log,log.len()),
    decreases i,
{
    if log.take(i).contains(log[i]) {
        let j=choose|j:int|0<=j<i && log[j]==log[i];issued(log,j);
    } else {monotone(log,(i+1) as nat,log.len());}
}
pub proof fn adaptive(log:Seq<Point>,tape:Seq<nat>,i:int,j:int)
    requires fresh(log,log.len())<=tape.len(),0<=i<log.len(),0<=j<log.len(),
        log[i]!=log[j],tape[slot(log,i) as int]==tape[slot(log,j) as int],
    ensures finite::repeats(tape),
{
    unique(log,i,j);issued(log,i);issued(log,j);
    let u=slot(log,i);let v=slot(log,j);
    if u<v {assert(0<=u<v<tape.len());} else {assert(0<=v<u<tape.len());}
}
pub open spec fn mass(m:nat,s:Seq<nat>,q:nat,win:spec_fn(Seq<nat>)->bool)->nat
    decreases q,0nat,0nat,
{if q==0 {if win(s) {1} else {0}} else {row(m,s,(q-1) as nat,m,win)}}
pub open spec fn row(m:nat,s:Seq<nat>,r:nat,n:nat,win:spec_fn(Seq<nat>)->bool)->nat
    decreases r,1nat,n,
{if n==0 {0} else {row(m,s,r,(n-1) as nat,win)+mass(m,s.push((n-1) as nat),r,win)}}
proof fn cover(m:nat,s:Seq<nat>,q:nat,win:spec_fn(Seq<nat>)->bool)
    requires forall|t:Seq<nat>| #[trigger] win(t) ==> finite::repeats(t),
    ensures mass(m,s,q,win)<=finite::wins(m,s,q),
    decreases q,0nat,0nat,
{if q>0 {cover_row(m,s,(q-1) as nat,m,win);} else {assert(win(s)==>finite::repeats(s));}}
proof fn cover_row(m:nat,s:Seq<nat>,r:nat,n:nat,win:spec_fn(Seq<nat>)->bool)
    requires forall|t:Seq<nat>| #[trigger] win(t) ==> finite::repeats(t),
    ensures row(m,s,r,n,win)<=finite::row(m,s,r,n),
    decreases r,1nat,n,
{if n>0 {let k=(n-1) as nat;cover_row(m,s,r,k,win);cover(m,s.push(k),r,win);}}
pub open spec fn won(log:Seq<Point>,t:Seq<nat>)->bool {
    fresh(log,log.len())<=t.len() && exists|i:int,j:int|0<=i<log.len() && 0<=j<log.len()
       && log[i]!=log[j] && t[slot(log,i) as int]==t[slot(log,j) as int]
}
pub proof fn birthday(q:nat,run:spec_fn(Seq<nat>)->Seq<Point>)
    ensures ({
        let m=finite::space();let win=|t:Seq<nat>|won(run(t),t);
        2*m*mass(m,Seq::empty(),q,win)<=q*(q-1)*finite::power(m,q)
    }),
{
    let m=finite::space();let win=|t:Seq<nat>|won(run(t),t);
    assert forall|t:Seq<nat>| #[trigger] win(t) implies finite::repeats(t) by {
        let l=run(t);let (i,j)=choose|i:int,j:int|0<=i<l.len() && 0<=j<l.len()
            && l[i]!=l[j] && t[slot(l,i) as int]==t[slot(l,j) as int];adaptive(l,t,i,j);
    }
    cover(m,Seq::empty(),q,win);finite::challenge_bound(q);
    assert(2*m*mass(m,Seq::empty(),q,win)<=2*m*finite::wins(m,Seq::empty(),q)) by(nonlinear_arith)
        requires mass(m,Seq::empty(),q,win)<=finite::wins(m,Seq::empty(),q);
}
}

verus! {
use crate::reduction::{self as md,Bytes,Input,Compression};
pub open spec fn path(c:Compression,iv:Bytes,x:Input)->Seq<Point> {
    let b=md::blocks(md::message(x)); Seq::new(b.len(),|i:int|md::point(c,iv,b,i))
}
pub proof fn traced(c:Compression,iv:Bytes,x:Input,y:Input,prior:Seq<Point>,t:Seq<nat>)
    requires md::valid(x),md::valid(y),x!=y,md::hash(c,iv,x)==md::hash(c,iv,y),
        ({
            let log=prior+path(c,iv,x)+path(c,iv,y);
            fresh(log,log.len())<=t.len() && forall|i:int|prior.len()<=i<log.len() ==>
                finite::rank(c(log[i]))==t[#[trigger] slot(log,i) as int]
        }),
    ensures ({
        let log=prior+path(c,iv,x)+path(c,iv,y);won(log,t) &&
        log.len()==prior.len()+md::count(md::message(x).len())+md::count(md::message(y).len())
    }),
{
    let a=md::blocks(md::message(x));let b=md::blocks(md::message(y));
    let left=path(c,iv,x);let right=path(c,iv,y);let log=prior+left+right;
    md::extract(c,iv,x,y);
    let (i,j)=choose|i:int,j:int|0<=i<a.len() && 0<=j<b.len()
        && md::merge(c,md::point(c,iv,a,i),md::point(c,iv,b,j))
        && md::point(c,iv,a,i).1.len()==64 && md::point(c,iv,b,j).1.len()==64;
    let u=prior.len()+i;let v=prior.len()+left.len()+j;
    assert(log[u]==left[i] && log[v]==right[j]);
    assert(t[slot(log,u) as int]==t[slot(log,v) as int]);
}
}

verus! {
pub proof fn repeat_query(x:Point)
    ensures slot(seq![x,x],0)==0,slot(seq![x,x],1)==0,
{
    let l=seq![x,x];assert(l[0]==x && l[1]==x);
    assert(l.take(1)[0]==l[1]);assert(!l.take(0).contains(l[0]));
    unique(l,0,1);
}
pub proof fn work(c:Compression,iv:Bytes,x:Input,y:Input,prior:Seq<Point>)
    ensures (prior+path(c,iv,x)+path(c,iv,y)).len()==prior.len()+md::count(md::message(x).len())+md::count(md::message(y).len()),
{}
}
