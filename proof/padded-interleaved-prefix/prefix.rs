//! A receiver's exposed request bytes drive both continuations.
use vstd::prelude::*;
use crate::{duplex as d,interleave as a,noise,probability::Population,product::rows as r,
    read,stopped as st,traffic as t,traffic_keys as k,two};
verus! {
pub struct Reader {pub rule:read::Rule,pub budget:nat}
pub struct Policy {
    pub launch:spec_fn(a::Prefix)->two::Following,
    pub reader:spec_fn(a::Prefix,st::History)->Reader,
    pub respond:spec_fn(a::Prefix,a::Prefix)->bool,
    pub test:spec_fn(a::Prefix,a::Prefix,d::Frame)->bool,
}
pub open spec fn limit(g:Reader,w:Seq<u8>)->nat {if g.budget<w.len(){g.budget}else{w.len()}}
pub open spec fn bytes(g:Reader,w:Seq<u8>)->Seq<u8> {w.take(read::cut(g.rule,w,limit(g,w)) as int)}
pub open spec fn received(g:Reader,f:d::Frame)->d::Frame {
    match f {None=>None,Some(w)=>Some(bytes(g,w))}
}
pub open spec fn seen(z:Policy,x:a::Prefix,v:two::View)->a::Prefix {
    a::Prefix{handshake:v.history,application:match v.traffic {
        None=>None,Some((req,_))=>Some(received((z.reader)(x,v.history),req)),
    }}
}
pub open spec fn stock(f:d::Frame)->bool {
    match f {Some(w)=>w.len()==16425,None=>false}
}
pub open spec fn continuation(g:Reader,next:d::Next)->d::Next {
    |req:d::Frame|{let got=received(g,req);if stock(got){next(got)}else{None}}
}
pub open spec fn policy(z:Policy,x:a::Prefix,p:st::Policy)->st::Policy {
    st::Policy{application:|h:st::History|{
        let c=(p.application)(h);let g=(z.reader)(x,h);
        (c.0,continuation(g,c.1),|req:d::Frame,_:d::Frame|(c.2)(received(g,req),None))
    },..p}
}
pub open spec fn launch(z:Policy,x:a::Prefix)->two::Following {
    let f=(z.launch)(x);two::Following{policies:|i:nat|policy(z,x,(f.policies)(i)),..f}
}
pub open spec fn schedule(z:Policy)->a::Schedule {
    a::Schedule{launch:|x|launch(z,x),respond:|x,v|(z.respond)(x,seen(z,x,v)),
        test:|x,v,result|(z.test)(x,seen(z,x,v),result)}
}
pub open spec fn send(p:a::Pending,allow:bool,bit:bool)->d::Frame {
    match p {a::Pending::Open(_,req,next,key) if allow=>k::wire(next(req),bit,key),_=>None}
}
pub open spec fn run<P:noise::Primitives>(first:two::Start,b:Population,p:st::Policies,z:Policy,
    i:nat,j:nat,l:bool,h:bool)->bool {
    let pending=a::before::<P>(first,p,i,l);let x=a::visible(pending);let f=launch(z,x);
    let y=seen(z,x,two::project::<P>(two::start(b,f),f.policies,j,h));
    (z.test)(x,y,send(pending,(z.respond)(x,y),l))
}
pub proof fn same_run<P:noise::Primitives>(first:two::Start,b:Population,p:st::Policies,z:Policy,
    i:nat,j:nat,l:bool,h:bool)
    ensures run::<P>(first,b,p,z,i,j,l,h)==a::run::<P>(first,b,p,schedule(z),i,j,l,h),
{match a::before::<P>(first,p,i,l){a::Pending::Open(..)=>{},_=>{}}}
pub open spec fn total<P:noise::Primitives>(first:two::Start,b:Population,p:st::Policies,z:Policy,l:bool,h:bool)->nat {
    r::sum(first.law,|i:nat|r::sum(b,|j:nat|if run::<P>(first,b,p,z,i,j,l,h){1nat}else{0nat}))
}
pub proof fn counts<P:noise::Primitives>(first:two::Start,b:Population,p:st::Policies,z:Policy,l:bool,h:bool)
    ensures total::<P>(first,b,p,z,l,h)==a::total::<P>(first,b,p,schedule(z),l,h),
{
    hide(run);hide(a::run);hide(r::sum);
    let left=|i:nat|r::sum(b,|j:nat|if run::<P>(first,b,p,z,i,j,l,h){1nat}else{0nat});
    let right=|i:nat|r::sum(b,|j:nat|if a::run::<P>(first,b,p,schedule(z),i,j,l,h){1nat}else{0nat});
    assert forall|i:nat|left(i)==#[trigger] right(i) by {
        assert((|j:nat|if run::<P>(first,b,p,z,i,j,l,h){1nat}else{0nat}) =~=
              (|j:nat|if a::run::<P>(first,b,p,schedule(z),i,j,l,h){1nat}else{0nat})) by {
            assert forall|j:nat|run::<P>(first,b,p,z,i,j,l,h)==#[trigger] a::run::<P>(first,b,p,schedule(z),i,j,l,h)
                by {same_run::<P>(first,b,p,z,i,j,l,h);}
        }
    }
    assert(left =~= right);
}
pub proof fn comparison<P:noise::Primitives>(first:two::Start,b:Population,p:st::Policies,z:Policy)
    requires forall|j:nat|j<r::size(b) ==> two::valid::<P>(first,#[trigger] two::observing(p,two::next::<P>(b,a::defer(schedule(z)),j))),
        forall|i:nat|i<r::size(first.law) ==> {let f=a::defer(schedule(z))(#[trigger] two::project::<P>(first,p,i,true));
            two::valid::<P>(two::start(b,f),f.policies)},
    ensures ({
        let select=a::defer(schedule(z));
        let left=r::sum(b,|j:nat|two::fee::<P>(first,two::observing(p,two::next::<P>(b,select,j))));
        let right=r::sum(first.law,|i:nat|{let f=select(two::project::<P>(first,p,i,true));two::fee::<P>(two::start(b,f),f.policies)});
        t::dist(two::scale()*total::<P>(first,b,p,z,false,false),two::scale()*total::<P>(first,b,p,z,true,true))<=left+right
    }),
{
    hide(two::fee);hide(two::scale);hide(r::sum);hide(total);hide(a::total);
    hide(two::project);hide(two::observing);hide(two::valid);hide(a::defer);hide(schedule);hide(t::dist);
    a::comparison::<P>(first,b,p,schedule(z));
    counts::<P>(first,b,p,z,false,false);counts::<P>(first,b,p,z,true,true);
}
/// Replacing bytes beyond the actual stopping position and the whole B
/// response preserves all scheduler and test inputs at the documented width.
pub proof fn hidden_suffix(z:Policy,x:a::Prefix,h:st::History,g:Reader,one:Seq<u8>,other:Seq<u8>,
    b1:d::Frame,b2:d::Frame,next:d::Next,pending:a::Pending,bit:bool)
    requires g==(z.reader)(x,h),one.len()==16425,other.len()==16425,
        other.take(bytes(g,one).len() as int)==bytes(g,one),
    ensures ({
        let p=two::View{history:h,traffic:Some((Some(one),b1))};
        let q=two::View{history:h,traffic:Some((Some(other),b2))};
        let a=seen(z,x,p);let b=seen(z,x,q);
        &&& a==b && (z.respond)(x,a)==(z.respond)(x,b)
        &&& (z.test)(x,a,send(pending,(z.respond)(x,a),bit))==(z.test)(x,b,send(pending,(z.respond)(x,b),bit))
        &&& continuation(g,next)(Some(one))==continuation(g,next)(Some(other))
        &&& bytes(g,one).len()<16425 ==> continuation(g,next)(Some(one)).is_none()
    }),
{
    let n=limit(g,one);let k=read::cut(g.rule,one,n);read::bounded(g.rule,one,n);
    assert(bytes(g,one).len()==k);
    read::unchanged_suffix(g.rule,one,other,n);
}
pub open spec fn fixed(n:nat)->Reader {Reader{rule:|_:Seq<u8>|false,budget:n}}
pub proof fn fixed_cut(w:Seq<u8>,n:nat)
    ensures read::cut(fixed(n).rule,w,n)==n,
    decreases n,
{if n>0{fixed_cut(w,(n-1) as nat);}}
pub open spec fn native_gate(x:a::Prefix,y:a::Prefix)->bool {
    match (x.application,y.application){(Some(Some(a)),Some(Some(b)))=>b.len()==a.len(),_=>false}
}
pub proof fn native_read(x:a::Prefix,h:st::History,w:Seq<u8>,other:d::Frame,z:Policy,short:bool,next:d::Next)
    requires x.application matches Some(Some(a)) && a.len()==16425,w.len()==16425,
        (z.reader)(x,h)==fixed(if short{11nat}else{16425nat}),
    ensures ({
        let full=two::View{history:h,traffic:Some((Some(w),other))};let y=seen(z,x,full);
        &&& y.application==Some(Some(w.take(if short{11int}else{16425int})))
        &&& native_gate(x,y)==!short
        &&& continuation((z.reader)(x,h),next)(Some(w))==if short{None}else{next(Some(w))}
    }),
{
    let n=if short{11nat}else{16425nat};fixed_cut(w,n);assert(w.take(16425) =~= w);
}
pub open spec fn replay(z:Policy,short:bool)->Policy {
    Policy{reader:|_:a::Prefix,_:st::History|fixed(if short{11nat}else{16425nat}),
        respond:|x:a::Prefix,y:a::Prefix|native_gate(x,y),..z}
}
pub proof fn resume_native(z:Policy,first:st::History,request:Seq<u8>,next:d::Next,key:Seq<u8>,
    b:st::History,wire:Seq<u8>,b_response:d::Frame,short:bool,bit:bool)
    requires request.len()==16425,wire.len()==16425,
    ensures ({
        let pending=a::Pending::Open(first,Some(request),next,key);let x=a::visible(pending);
        let policy=replay(z,short);let mid=two::View{history:b,traffic:Some((Some(wire),b_response))};
        let y=seen(policy,x,mid);
        &&& (policy.respond)(x,y)==!short
        &&& send(pending,(policy.respond)(x,y),bit)==if short{None}else{k::wire(next(Some(request)),bit,key)}
    }),
{
    let x=a::visible(a::Pending::Open(first,Some(request),next,key));
    native_read(x,b,wire,b_response,replay(z,short),short,next);
}
}
