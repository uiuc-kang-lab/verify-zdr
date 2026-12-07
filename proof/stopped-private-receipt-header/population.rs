use vstd::prelude::*;
use confined_boundary::{forward_bank as bank,forward_client as source,forwarded_receipt as origin,
    packet_events as cv,public_key_sampling as curve};
use crate::{cuts::{pass,third},law::{self,Replies},observer::{self,Readings}};

verus! {
pub struct Reached {
    pub readings:Readings,
    pub audit:spec_fn(u8,u8)->source::Trial,
}
pub struct Stratum {
    pub weight:nat, pub owner:origin::Owner,pub past:Seq<cv::Event>,
    pub at:spec_fn(nat)->Option<Reached>,pub header_limit:nat,
}
pub enum Which { Header, Both, Residual }
pub open spec fn missing(r:Reached,x:u8,y:u8,owner:origin::Owner,past:Seq<cv::Event>,ei:origin::Bytes,
    fd:spec_fn(origin::Bytes)->origin::Bytes)->bool
{
    let t=(r.audit)(x,y);
    let bytes=(r.readings)(x,y).final_bytes;
    match t.source {
        None=>true,
        Some(s)=>bytes.len()<88 || bytes.subrange(40,88)!=s.first
            || bytes.skip((bytes.len()-36) as int)!=s.wire
            || origin::exception(source::row(t),owner,past,ei,fd),
    }
}
pub open spec fn hit(public:bank::Public,h:Stratum,i:nat)->bool {
    bank::hit(public,origin::frozen(h.past,h.owner),i)
}
pub open spec fn ballot(h:Stratum,i:nat,k:int,public:bank::Public,fd:bank::Public,which:Which)->Replies {
    |x:u8,y:u8| match (h.at)(i) {
        None=>None,
        Some(r)=>{
            let a=(r.readings)(x,y);
            let credit=observer::threshold(third(x,y) as nat,a.final_bytes);
            let keep=match which {
                Which::Header=>true,
                Which::Both=>credit,
                Which::Residual=>credit && !hit(public,h,i)
                    && missing(r,x,y,h.owner,h.past,bank::drawn(public,i),fd),
            };
            if keep {a.early} else {None}
        },
    }
}
pub proof fn same_vote(h:Stratum,i:nat,k:int,x:u8,y:u8,public:bank::Public,fd:bank::Public)
    ensures pass(x,y,k,ballot(h,i,k,public,fd,Which::Both)(x,y))
        == match (h.at)(i) {Some(r)=>observer::vote(x,y,k,(r.readings)(x,y)),None=>false},
{}
pub proof fn covers(h:Stratum,i:nat,k:int,x:u8,y:u8,public:bank::Public,fd:bank::Public)
    requires !hit(public,h,i),pass(x,y,k,ballot(h,i,k,public,fd,Which::Both)(x,y)),
    ensures pass(x,y,k,ballot(h,i,k,public,fd,Which::Residual)(x,y)),
{
    let r=(h.at)(i).unwrap();
    let a=(r.readings)(x,y);
    let t=(r.audit)(x,y);
    let row=source::row(t);
    let ei=bank::drawn(public,i);
    if !missing(r,x,y,h.owner,h.past,ei,fd) {
        assert(t.source.is_some());
        assert(origin::associated(row,h.owner,h.past,ei));
        origin::terminal_origin(row.events,h.past,h.owner,row.first,row.ct,row.digest,fd);
        assert(hit(public,h,i));
    }
}

pub proof fn low_subset(x:u8,n:nat,k:int,a:Replies,b:Replies)
    requires n<=256,forall|y:u8| #[trigger] pass(x,y,k,a(x,y)) ==> pass(x,y,k,b(x,y)),
    ensures law::low_hits(x,n,k,a)<=law::low_hits(x,n,k,b),law::low_hits(x,n,k,a)<=n,
    decreases n,
{
    if n>0 {low_subset(x,(n-1) as nat,k,a,b);}
}
pub proof fn subset(n:nat,k:int,a:Replies,b:Replies)
    requires n<=32,forall|x:u8,y:u8| x<32 && #[trigger] pass(x,y,k,a(x,y)) ==> pass(x,y,k,b(x,y)),
    ensures law::hits(n,k,a)<=law::hits(n,k,b),law::hits(n,k,a)<=256*n,
    decreases n,
{
    if n>0 {
        let x=(n-1) as u8;
        subset((n-1) as nat,k,a,b); low_subset(x,256,k,a,b);
    }
}
pub open spec fn count(h:Stratum,i:nat,k:int,public:bank::Public,fd:bank::Public,q:Which)->nat {
    law::hits(32,k,ballot(h,i,k,public,fd,q))
}
pub open spec fn qualified(h:Stratum,k:int)->bool{
    forall|i:nat| i<curve::alphabet() && #[trigger] (h.at)(i) is Some ==>
        observer::bounded((h.at)(i).unwrap().readings,k,h.header_limit)
}
pub proof fn fiber(h:Stratum,i:nat,k:int,public:bank::Public,fd:bank::Public)
    requires i<curve::alphabet(),qualified(h,k),0<=k<=4,
    ensures ({
        let all=count(h,i,k,public,fd,Which::Header);let both=count(h,i,k,public,fd,Which::Both);
        let bad=count(h,i,k,public,fd,Which::Residual);
        &&& both<=all<=8192 && all<=h.header_limit
        &&& (h.at)(i) is None ==> all==0
        &&& !hit(public,h,i) ==> both<=bad
    }),
{
    let a=ballot(h,i,k,public,fd,Which::Header);let b=ballot(h,i,k,public,fd,Which::Both);
    let e=ballot(h,i,k,public,fd,Which::Residual);
    subset(32,k,b,a);subset(32,k,a,a);
    if let Some(r)=(h.at)(i) {
        assert(a =~= observer::early(r.readings));
    } else {
        law::all_groups(32,k,a,None);
    }
    if !hit(public,h,i) {
        assert forall|x:u8,y:u8| x<32 && #[trigger] pass(x,y,k,b(x,y)) implies pass(x,y,k,e(x,y)) by {
            covers(h,i,k,x,y,public,fd);
        }
        subset(32,k,b,e);
    }
}
pub struct Totals {pub mass:nat,pub reached:nat,pub headers:nat,pub both:nat,pub residual:nat,pub bank_headers:nat}
pub open spec fn zero()->Totals {Totals{mass:0,reached:0,headers:0,both:0,residual:0,bank_headers:0}}
pub open spec fn inner(h:Stratum,n:nat,k:int,public:bank::Public,fd:bank::Public)->Totals
    decreases n,
{
    if n==0 {zero()} else {
        let i=(n-1) as nat;
        let t=inner(h,i,k,public,fd);
        let a=count(h,i,k,public,fd,Which::Header);
        Totals{mass:t.mass+8192,reached:t.reached+if (h.at)(i).is_some(){8192nat}else{0nat},headers:t.headers+a,
            both:t.both+count(h,i,k,public,fd,Which::Both),residual:t.residual+count(h,i,k,public,fd,Which::Residual),
            bank_headers:t.bank_headers+if hit(public,h,i){a}else{0nat}}
    }
}
pub proof fn inner_bound(h:Stratum,n:nat,k:int,public:bank::Public,fd:bank::Public)
    requires n<=curve::alphabet(),qualified(h,k),0<=k<=4,
    ensures ({
        let t=inner(h,n,k,public,fd);
        &&& t.both<=t.headers<=t.reached<=t.mass==8192*n
        &&& t.headers<=h.header_limit*bank::tickets(|i:nat|(h.at)(i).is_some(),n)
        &&& t.both<=t.residual+t.bank_headers
        &&& t.bank_headers<=h.header_limit*bank::tickets(|i:nat|bank::hit(public,origin::frozen(h.past,h.owner),i),n)
    }),
    decreases n,
{
    if n>0 {
        let i=(n-1) as nat;
        inner_bound(h,i,k,public,fd);fiber(h,i,k,public,fd);
        let f=|j:nat|bank::hit(public,origin::frozen(h.past,h.owner),j);
        let h0=bank::tickets(f,i);let h1=bank::tickets(f,n);
        let reached=|j:nat|(h.at)(j).is_some();
        let r0=bank::tickets(reached,i);let r1=bank::tickets(reached,n);
        if reached(i) {
            assert(h.header_limit*r1==h.header_limit*r0+h.header_limit) by(nonlinear_arith) requires r1==r0+1;
        }
        if f(i) {
            assert(h.header_limit*h1==h.header_limit*h0+h.header_limit) by(nonlinear_arith) requires h1==h0+1;
        }
    }
}

pub struct LawTotals {pub counts:Totals,pub bank_capacity:nat,pub header_capacity:nat}
pub open spec fn law_total(rows:Seq<Stratum>,k:int,public:bank::Public,fd:bank::Public)->LawTotals
    decreases rows.len(),
{
    if rows.len()==0 {LawTotals{counts:zero(),bank_capacity:0,header_capacity:0}} else {
        let a=law_total(rows.drop_last(),k,public,fd);
        let h=rows.last();let w=h.weight;let b=inner(h,curve::alphabet(),k,public,fd);let c=a.counts;
        LawTotals{counts:Totals{mass:c.mass+w*b.mass,reached:c.reached+w*b.reached,headers:c.headers+w*b.headers,
            both:c.both+w*b.both,residual:c.residual+w*b.residual,bank_headers:c.bank_headers+w*b.bank_headers},
            header_capacity:a.header_capacity+w*(h.header_limit*bank::tickets(|i:nat|(h.at)(i).is_some(),curve::alphabet())),
            bank_capacity:a.bank_capacity+w*(h.header_limit*(2*origin::frozen(h.past,h.owner).len()))}
    }
}
proof fn scaled(x:nat,y:nat,w:nat) requires x<=y, ensures w*x<=w*y,
{ assert(w*x<=w*y) by(nonlinear_arith) requires x<=y,w>=0; }

pub proof fn conditioned(rows:Seq<Stratum>,k:int,public:bank::Public,fd:bank::Public)
    requires 0<=k<=4,curve::standard_quotient(public),
        forall|j:int| 0<=j<rows.len() ==> qualified(#[trigger] rows[j],k),
    ensures ({
        let a=law_total(rows,k,public,fd);let c=a.counts;
        &&& c.both<=c.headers<=c.reached<=c.mass
        &&& c.headers<=a.header_capacity && c.both<=c.residual+c.bank_headers && c.bank_headers<=a.bank_capacity
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let p=rows.drop_last();let h=rows.last();let w=h.weight;let n=curve::alphabet();
        assert forall|j:int| 0<=j<p.len() implies qualified(#[trigger] p[j],k) by {assert(p[j]==rows[j]);}
        conditioned(p,k,public,fd);
        inner_bound(h,n,k,public,fd);
        bank::archive_bound(public,origin::frozen(h.past,h.owner),n);
        let c=inner(h,n,k,public,fd);
        let tickets=bank::tickets(|i:nat|bank::hit(public,origin::frozen(h.past,h.owner),i),n);
        let cap=2*origin::frozen(h.past,h.owner).len();
        scaled(tickets,cap,h.header_limit);
        scaled(c.bank_headers,h.header_limit*cap,w);
        scaled(c.headers,h.header_limit*bank::tickets(|i:nat|(h.at)(i).is_some(),n),w);
        scaled(c.both,c.headers,w);scaled(c.headers,c.reached,w);scaled(c.reached,c.mass,w);
        scaled(c.both,c.residual+c.bank_headers,w);
        assert(w*(c.residual+c.bank_headers)==w*c.residual+w*c.bank_headers) by(nonlinear_arith);
    }
}

pub open spec fn minimum(x:nat,y:nat)->nat {if x<=y {x}else{y}}
pub open spec fn priced(a:LawTotals)->nat {
    minimum(a.counts.reached,minimum(a.header_capacity,a.counts.residual+a.bank_capacity))
}

// Independent real rate for the identical private test, with its own (positive) denominator.
pub proof fn gap(rows:Seq<Stratum>,k:int,public:bank::Public,fd:bank::Public,real_yes:nat,real_total:nat)
    requires 0<real_total,real_yes<=real_total,0<=k<=4,curve::standard_quotient(public),
        forall|j:int| 0<=j<rows.len() ==> qualified(#[trigger] rows[j],k),
        law_total(rows,k,public,fd).counts.mass>0,
    ensures ({
        let a=law_total(rows,k,public,fd);let c=a.counts;
        let upper=if c.headers<c.residual+c.bank_headers {c.headers}else{c.residual+c.bank_headers};
        &&& (real_yes*c.mass) as int-(real_total*c.both) as int >= (real_yes*c.mass) as int-(real_total*upper) as int
        &&& (real_yes*c.mass) as int-(real_total*c.both) as int >= (real_yes*c.mass) as int-(real_total*priced(a)) as int
    }),
{
    conditioned(rows,k,public,fd);
    let c=law_total(rows,k,public,fd).counts;
    let upper=if c.headers<c.residual+c.bank_headers {c.headers}else{c.residual+c.bank_headers};
    scaled(c.both,upper,real_total);scaled(c.both,priced(law_total(rows,k,public,fd)),real_total);
}

}
