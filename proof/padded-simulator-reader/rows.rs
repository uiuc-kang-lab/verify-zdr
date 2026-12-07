//! Every ticket in the enumerated supported roster selects well-framed application messages.
use vstd::prelude::*;
use roster::{duplex as d,first,noise,odh_traffic as o,product::rows as tickets,
    second_mix,split_law,stopped,support,traffic_keys as k,two,workers as w};
use crate::{application as a,population as pop,reader};
verus! {
pub open spec fn in_range(ws:w::Workers,u:w::Rows)->bool decreases ws.len() {
    ws.len()==u.len() && (ws.len()==0 || (u.last()<tickets::size(ws.last().law) && in_range(ws.drop_last(),u.drop_last())))
}
proof fn children(ws:w::Workers,last:w::Worker,u:w::Rows,weight:nat,n:nat,i:int)
    requires in_range(ws,u),n<=tickets::size(last.law),0<=i<pop::branch(last.law,u,weight,n).len(),
    ensures in_range(ws.push(last),pop::branch(last.law,u,weight,n)[i].0),decreases n,
{
    if n>0 {
        let j=(n-1) as nat;let prev=pop::branch(last.law,u,weight,j);
        if i<prev.len(){children(ws,last,u,weight,j,i);}else{
            assert(ws.push(last).drop_last() =~= ws);assert(u.push(j).drop_last() =~= u);
        }
    }
}
proof fn expanded(ws:w::Workers,last:w::Worker,l:a::Law<w::Rows>,i:int)
    requires forall|j:int|0<=j<l.len() ==> in_range(ws,#[trigger] l[j].0),
        0<=i<pop::expand(l,last.law).len(),
    ensures in_range(ws.push(last),pop::expand(l,last.law)[i].0),decreases l.len(),
{
    if l.len()>0 {let prev=l.drop_last();let prefix=pop::expand(prev,last.law);
        if i<prefix.len(){
            assert forall|j:int|0<=j<prev.len() implies in_range(ws,#[trigger] prev[j].0) by {assert(prev[j]==l[j]);}
            expanded(ws,last,prev,i);
        }else {
            assert(l.last()==l[l.len()-1]);children(ws,last,l.last().0,l.last().1,tickets::size(last.law),i-prefix.len());
        }
    }
}
pub proof fn enumerated(ws:w::Workers,i:int)
    requires 0<=i<pop::rows(ws).len(),ensures in_range(ws,pop::rows(ws)[i].0),decreases ws.len(),
{
    if ws.len()>0 {let prev=ws.drop_last();let l=pop::rows(prev);
        assert forall|j:int|0<=j<l.len() implies in_range(prev,#[trigger] l[j].0) by {enumerated(prev,j);}
        expanded(prev,ws.last(),l,i);assert(prev.push(ws.last()) =~= ws);
    }
}
pub proof fn worker<N:noise::Primitives>(worker:w::Worker,h:w::Views,j:nat,b:bool)
    requires support::supported::<N>(worker),j<tickets::size(worker.law),
    ensures match w::view::<N>(worker,h,j,b).traffic {Some((q,r))=> reader::framed(q) && reader::framed(r),None=>true},
{
    let p=worker.law;let width=tickets::width(p);let i=tickets::context(p,j);let u=tickets::key(p,j);
    assert(width>0) by(nonlinear_arith) requires width==p.samples*p.samples,p.samples>0;
    vstd::arithmetic::div_mod::lemma_fundamental_div_mod(j as int,width as int);
    assert(i<p.contexts) by(nonlinear_arith) requires j<p.contexts*width,j==width*i+u,width>0;
    let following=(worker.choose)(h);let rule=(following.policies)(i);let caller=(following.callers)(i);
    let n=p.setup(u).public().names;let v=first::honest(p,u);let offer=stopped::offered(rule,n.1);
    if stopped::accept(rule,n.1,offer){
        let one=o::packet::<N>(caller,n,v.1);let h1=stopped::first_read(rule,offer,one);
        if h1.first==Some(confined_boundary::effects::frame(one)){
            let z=o::flight::<N>(p.group,caller,n,v.1);let key=second_mix::derive(second_mix::mac::<N>(),v.0,z.input);
            let two=second_mix::flight::<N>(z.public,z.prior,key);let h2=stopped::second_read(rule,h1,two);
            if h2.second==Some(confined_boundary::effects::frame(two)){
                let ctx=support::local_application(worker,h,i,h2);assert(d::legal(ctx));
                let keys=split_law::derive(second_mix::mac::<N>(),key.0);
                reader::wire(ctx.0,b,keys.0);reader::wire((ctx.1)(k::wire(ctx.0,b,keys.0)),b,keys.1);
            }
        }
    }
}
pub proof fn views<N:noise::Primitives>(ws:w::Workers,u:w::Rows,b:bool)
    requires in_range(ws,u),forall|i:int|0<=i<ws.len() ==> support::supported::<N>(#[trigger] ws[i]),
    ensures reader::well_formed(w::views::<N>(ws,u,b)),decreases ws.len(),
{
    if ws.len()>0 {let p=ws.drop_last();let prior=w::views::<N>(p,u.drop_last(),b);
        assert forall|i:int|0<=i<p.len() implies support::supported::<N>(#[trigger] p[i]) by {assert(p[i]==ws[i]);}
        views::<N>(p,u.drop_last(),b);assert(ws.last()==ws[ws.len()-1]);
        worker::<N>(ws.last(),prior,u.last(),b);
        let v=w::views::<N>(ws,u,b);
        assert forall|i:int|0<=i<v.len() implies match #[trigger] v[i].traffic {
            Some((q,r))=>reader::framed(q) && reader::framed(r),None=>true,
        } by {if i<prior.len(){assert(v[i]==prior[i]);}}
    }
}
}
