use vstd::prelude::*;
use crate::{observer as o, blocks as b, primitive};
use crate::blind::Candidate;
verus! {
pub enum Op { End, Seal(o::Query), Replay(o::Record), Novel(Candidate,bool,bool), Malformed }
pub type Trace=Seq<Op>;
pub open spec fn events(p:o::Policy,b:b::Table,h:o::History,s:Option<o::Record>,q:nat,n:nat)->Trace decreases n {
    if n==0 {Seq::empty()} else {let k=b::stream(b);let t=b::tag(b);match p(h) {
        o::Command::Halt(_)=>seq![Op::End],
        o::Command::Encrypt(x)=>if s.is_some(){seq![Op::End]} else {
            let rec=o::issued(x,k,t);seq![Op::Seal(x)]+events(p,b,h.push(o::returned(rec)),Some(rec),q,(n-1) as nat)
        },
        o::Command::Open(c)=>if q==0 {seq![Op::End]} else if o::replay(s,c) {
            seq![Op::Replay(s.unwrap())]+events(p,b,h.push(o::Reply::Plain(s.unwrap().input.plaintext)),s,(q-1) as nat,(n-1) as nat)
        } else {
            let hit=c.tag.is_some() && o::valid(c,t);
            let op=if c.tag.is_some(){Op::Novel(c,s.is_some(),hit)}else{Op::Malformed};
            if hit {seq![op]} else {seq![op]+events(p,b,h.push(o::Reply::Bottom),s,(q-1) as nat,(n-1) as nat)}
        },
    }}
}
pub open spec fn success(xs:Trace)->bool {xs.len()>0 && xs.last() matches Op::Novel(_,_,true)}
proof fn last(x:Op,tail:Trace) ensures
    success(seq![x]+tail)==if tail.len()>0 {success(tail)} else {x matches Op::Novel(_,_,true)} {
    if tail.len()>0 {assert((seq![x]+tail).last()==tail.last());}
}
pub proof fn same_test(p:o::Policy,b:b::Table,h:o::History,s:Option<o::Record>,q:nat,n:nat,after:o::After)
    ensures ({
        let k=b::stream(b);let t=b::tag(b);let xs=events(p,b,h,s,q,n);let path=o::path(p,k,t,h,s,q,n);
        &&& success(xs)==(exists|i:int| 0<=i<path.len() && o::valid((#[trigger] path[i]).candidate,t))
        &&& o::vote(p,k,t,h,s,q,n,true,after)!=o::vote(p,k,t,h,s,q,n,false,after) ==> success(xs)
    }), decreases n {
    let k=b::stream(b);let t=b::tag(b);let path=o::path(p,k,t,h,s,q,n);
    o::first_novel(p,k,t,h,s,q,n,after);
    if n>0 {
        match p(h) {
            o::Command::Halt(_)=>{},
            o::Command::Encrypt(x)=>if s.is_none() {
                let rec=o::issued(x,k,t);let tail=h.push(o::returned(rec));
                same_test(p,b,tail,Some(rec),q,(n-1) as nat,after);
                last(Op::Seal(x),events(p,b,tail,Some(rec),q,(n-1) as nat));
            },
            o::Command::Open(c)=>if q>0 {
                let qq=(q-1) as nat;let nn=(n-1) as nat;
                if o::replay(s,c) {
                    let hh=h.push(o::Reply::Plain(s.unwrap().input.plaintext));
                    same_test(p,b,hh,s,qq,nn,after);last(Op::Replay(s.unwrap()),events(p,b,hh,s,qq,nn));
                } else if o::valid(c,t) {assert(path[0].candidate==c);}
                else {
                    let hh=h.push(o::Reply::Bottom);let base=o::path(p,k,t,hh,s,qq,nn);
                    same_test(p,b,hh,s,qq,nn,after);
                    last(if c.tag.is_some(){Op::Novel(c,s.is_some(),false)}else{Op::Malformed},events(p,b,hh,s,qq,nn));
                    if exists|i:int| 0<=i<base.len() && o::valid((#[trigger] base[i]).candidate,t) {
                        let i=choose|i:int| 0<=i<base.len() && o::valid((#[trigger] base[i]).candidate,t);
                        assert(path[i+1]==base[i]);
                    }
                    if exists|i:int| 0<=i<path.len() && o::valid((#[trigger] path[i]).candidate,t) {
                        let i=choose|i:int| 0<=i<path.len() && o::valid((#[trigger] path[i]).candidate,t);
                        assert(i>0 && path[i]==base[i-1]);
                    }
                }
            }
        }
    }
}
pub proof fn immediate_hit(p:o::Policy,b:b::Table,c:Candidate,q:nat,n:nat)
    requires n>0,q>0,p(Seq::empty())==o::Command::Open(c),o::valid(c,b::tag(b)),
    ensures events(p,b,Seq::empty(),None,q,n)==seq![Op::Novel(c,false,true)] {
}
pub struct Caps {pub plain:nat,pub body:nat,pub ad:nat}
pub open spec fn query_ok(x:o::Query,u:Caps)->bool {
    x.nonce<primitive::nonces() && x.plaintext.len()<=u.plain && x.ad.len()<=u.ad
}
pub open spec fn candidate_ok(c:Candidate,u:Caps)->bool {
    c.nonce<primitive::nonces() && c.text.len()<=u.body && c.ad.len()<=u.ad
}
pub open spec fn valid_op(op:Op,u:Caps)->bool {
    match op {Op::Seal(x)=>query_ok(x,u),Op::Novel(c,_,_)=>candidate_ok(c,u),
        Op::Replay(r)=>query_ok(r.input,u) && candidate_ok(r.output,u),_=>true}
}
pub open spec fn domain(xs:Trace,u:Caps)->bool {forall|i:int| 0<=i<xs.len() ==> #[trigger] valid_op(xs[i],u)}
#[derive(PartialEq,Eq)]
pub enum Class {End,Seal,Replay,Novel,Malformed}
pub open spec fn class(op:Op)->Class {
    match op {Op::End=>Class::End,Op::Seal(_)=>Class::Seal,Op::Replay(_)=>Class::Replay,
        Op::Novel(_,_,_)=>Class::Novel,Op::Malformed=>Class::Malformed}
}
pub open spec fn count(xs:Trace,c:Class)->nat decreases xs.len() {
    if xs.len()==0{0}else{(if class(xs[0])==c {1nat}else{0})+count(xs.skip(1),c)}
}
pub open spec fn opens(xs:Trace)->nat {count(xs,Class::Replay)+count(xs,Class::Novel)+count(xs,Class::Malformed)}
proof fn attached(op:Op,xs:Trace) ensures
    count(seq![op]+xs,Class::Seal)==count(xs,Class::Seal)+(if class(op)==Class::Seal{1nat}else{0}),
    opens(seq![op]+xs)==opens(xs)+(if class(op)==Class::Replay||class(op)==Class::Novel||class(op)==Class::Malformed{1nat}else{0}) {
    assert((seq![op]+xs).skip(1)=~=xs);
}
pub proof fn schedule(p:o::Policy,b:b::Table,h:o::History,s:Option<o::Record>,q:nat,n:nat)
    ensures ({
        let xs=events(p,b,h,s,q,n); xs.len()<=n && opens(xs)<=q &&
            count(xs,Class::Seal)<=if s.is_some(){0nat}else{1nat}
    }),decreases n {
    let k=b::stream(b);let t=b::tag(b);
    if n>0 {match p(h) {
        o::Command::Halt(_)=>{attached(Op::End,Seq::empty());},
        o::Command::Encrypt(x)=>if s.is_none(){
            let r=o::issued(x,k,t);let hh=h.push(o::returned(r));schedule(p,b,hh,Some(r),q,(n-1) as nat);
            attached(Op::Seal(x),events(p,b,hh,Some(r),q,(n-1) as nat));
        } else {attached(Op::End,Seq::empty());},
        o::Command::Open(c)=>if q==0 {attached(Op::End,Seq::empty());} else {
            let qq=(q-1) as nat;let nn=(n-1) as nat;
            if o::replay(s,c) {
                let hh=h.push(o::Reply::Plain(s.unwrap().input.plaintext));schedule(p,b,hh,s,qq,nn);
                attached(Op::Replay(s.unwrap()),events(p,b,hh,s,qq,nn));
            } else if o::valid(c,t) {attached(Op::Novel(c,s.is_some(),true),Seq::empty());}
            else {let hh=h.push(o::Reply::Bottom);schedule(p,b,hh,s,qq,nn);
                attached(if c.tag.is_some(){Op::Novel(c,s.is_some(),false)}else{Op::Malformed},events(p,b,hh,s,qq,nn));}
        }
    }}
}
pub enum Metric { Zero, Stream, Xor, Mac, AuthBytes, CompareTag, LookupBytes, SealReturn, ReplayReturn }
pub open spec fn macs(a:nat,n:nat)->nat {(a+15)/16+(n+15)/16+1}
pub open spec fn metric(op:Op,m:Metric)->nat {
    match op {
        Op::Seal(x)=>{
            let n=x.plaintext.len();let a=x.ad.len();
            match m {Metric::Zero=>1,Metric::Stream=>b::blocks64(n),Metric::Xor=>n,Metric::Mac=>macs(a,n),
                Metric::AuthBytes=>a+n,Metric::SealReturn=>n+16,_=>0}
        },
        Op::Replay(r)=>match m {Metric::LookupBytes=>28+r.output.ad.len()+r.output.text.len(),
                                Metric::ReplayReturn=>r.input.plaintext.len(),_=>0},
        Op::Novel(c,old,_)=>{
            let n=c.text.len();let a=c.ad.len();
            match m {Metric::Zero=>1,Metric::Mac=>macs(a,n),Metric::CompareTag=>1,Metric::AuthBytes=>a+n,
                Metric::LookupBytes=>if old{28+a+n}else{0},_=>0}
        },
        _=>0,
    }
}
pub open spec fn charge(xs:Trace,m:Metric)->nat decreases xs.len() {
    if xs.len()==0 {0}else{metric(xs[0],m)+charge(xs.skip(1),m)}
}
pub open spec fn limit(c:Class,u:Caps,m:Metric)->nat {
    match c {
        Class::Seal=>match m{Metric::Zero=>1,Metric::Stream=>b::blocks64(u.plain),Metric::Xor=>u.plain,
            Metric::Mac=>macs(u.ad,u.plain),Metric::AuthBytes=>u.ad+u.plain,Metric::SealReturn=>u.plain+16,_=>0},
        Class::Replay=>match m{Metric::LookupBytes=>28+u.ad+u.body,Metric::ReplayReturn=>u.plain,_=>0},
        Class::Novel=>match m{Metric::Zero=>1,Metric::Mac=>macs(u.ad,u.body),Metric::CompareTag=>1,
            Metric::AuthBytes=>u.ad+u.body,Metric::LookupBytes=>28+u.ad+u.body,_=>0},
        _=>0,
    }
}
proof fn one(op:Op,u:Caps,m:Metric)
    requires valid_op(op,u),ensures metric(op,m)<=limit(class(op),u,m) {
    match op {
        Op::Seal(x)=>{
            assert((x.plaintext.len()+63)/64<=(u.plain+63)/64) by(nonlinear_arith) requires x.plaintext.len()<=u.plain;
            assert((x.plaintext.len()+15)/16<=(u.plain+15)/16 && (x.ad.len()+15)/16<=(u.ad+15)/16) by(nonlinear_arith)
                requires x.plaintext.len()<=u.plain,x.ad.len()<=u.ad;
        },
        Op::Novel(c,_,_)=>{assert((c.text.len()+15)/16<=(u.body+15)/16 && (c.ad.len()+15)/16<=(u.ad+15)/16) by(nonlinear_arith)
            requires c.text.len()<=u.body,c.ad.len()<=u.ad;},
        _=>{},
    }
}
pub proof fn bounded(xs:Trace,u:Caps,m:Metric)
    requires domain(xs,u),
    ensures charge(xs,m)<=count(xs,Class::Seal)*limit(Class::Seal,u,m)+count(xs,Class::Novel)*limit(Class::Novel,u,m)
                          +count(xs,Class::Replay)*limit(Class::Replay,u,m),decreases xs.len() {
    if xs.len()>0 {
        let tail=xs.skip(1);assert forall|j:int| 0<=j<tail.len() implies #[trigger] valid_op(tail[j],u) by {assert(tail[j]==xs[j+1]);}
        bounded(tail,u,m);one(xs[0],u,m);
        broadcast use vstd::arithmetic::mul::lemma_mul_is_distributive_add_other_way;
        match class(xs[0]) {Class::Seal=>{},Class::Novel=>{},Class::Replay=>{},_=>{}}
    }
}
pub proof fn authenticator_bytes(c:Candidate)
    ensures primitive::input(c).len()==16*macs(c.ad.len(),c.text.len()) {primitive::chunks(c);}
pub open spec fn calls(op:Op)->Seq<b::Point> {
    match op {
        Op::Seal(x)=>seq![(x.nonce,0u32)]+b::points(x.nonce,x.plaintext.len()),
        Op::Novel(c,_,_)=>seq![(c.nonce,0u32)],_=>Seq::empty(),
    }
}
pub open spec fn addresses(xs:Trace)->Seq<b::Point> decreases xs.len() {
    if xs.len()==0 {Seq::empty()} else {calls(xs[0])+addresses(xs.skip(1))}
}
pub proof fn counted_points(xs:Trace)
    ensures addresses(xs).len()==charge(xs,Metric::Zero)+charge(xs,Metric::Stream),decreases xs.len() {
    if xs.len()>0 {counted_points(xs.skip(1));match xs[0] {Op::Seal(_)=>{},_=>{}}}
}
proof fn query_count(xs:Trace,u:Caps,q:nat)
    requires domain(xs,u),opens(xs)<=q,count(xs,Class::Seal)<=1,
    ensures addresses(xs).len()<=1+b::blocks64(u.plain)+q {
    hide(charge);hide(count);hide(addresses);hide(b::blocks64);
    bounded(xs,u,Metric::Zero);bounded(xs,u,Metric::Stream);counted_points(xs);
    let e=count(xs,Class::Seal);let n=count(xs,Class::Novel);let r=count(xs,Class::Replay);
    assert(limit(Class::Seal,u,Metric::Zero)==1 && limit(Class::Novel,u,Metric::Zero)==1 && limit(Class::Replay,u,Metric::Zero)==0);
    assert(limit(Class::Seal,u,Metric::Stream)==b::blocks64(u.plain) && limit(Class::Novel,u,Metric::Stream)==0 && limit(Class::Replay,u,Metric::Stream)==0);
    assert(charge(xs,Metric::Zero)<=e+n) by(nonlinear_arith) requires charge(xs,Metric::Zero)<=e*1+n*1+r*0;
    assert(charge(xs,Metric::Stream)<=b::blocks64(u.plain)) by(nonlinear_arith) requires
        e<=1,charge(xs,Metric::Stream)<=e*b::blocks64(u.plain)+n*0+r*0;
}
pub proof fn joint_bound(p:o::Policy,b:b::Table,q:nat,u:Caps,after:o::After)
    requires domain(events(p,b,Seq::empty(),None,q,q+2),u),
    ensures ({
        let h=Seq::empty();let xs=events(p,b,h,None,q,q+2);
        &&& o::vote(p,b::stream(b),b::tag(b),h,None,q,q+2,true,after)!=o::vote(p,b::stream(b),b::tag(b),h,None,q,q+2,false,after)
                ==> success(xs)
        &&& xs.len()<=q+2 && opens(xs)<=q && count(xs,Class::Seal)<=1
        &&& addresses(xs).len()==charge(xs,Metric::Zero)+charge(xs,Metric::Stream)
        &&& addresses(xs).len()<=1+b::blocks64(u.plain)+q
        &&& forall|m:Metric| #[trigger] charge(xs,m)<=
            count(xs,Class::Seal)*limit(Class::Seal,u,m)+count(xs,Class::Novel)*limit(Class::Novel,u,m)
            +count(xs,Class::Replay)*limit(Class::Replay,u,m)
    }) {
    let h=Seq::empty();let xs=events(p,b,h,None,q,q+2);
    same_test(p,b,h,None,q,q+2,after);schedule(p,b,h,None,q,q+2);counted_points(xs);
    assert forall|m:Metric| #[trigger] charge(xs,m)<=count(xs,Class::Seal)*limit(Class::Seal,u,m)
        +count(xs,Class::Novel)*limit(Class::Novel,u,m)+count(xs,Class::Replay)*limit(Class::Replay,u,m) by {bounded(xs,u,m);}
    query_count(xs,u,q);
}

pub open spec fn authenticated(b:b::Table,op:Op)->Option<Candidate> {
    match op {Op::Seal(x)=>Some(o::issued(x,b::stream(b),b::tag(b)).output),Op::Novel(c,_,_)=>Some(c),_=>None}
}
pub proof fn packet_mac(b:b::Table,op:Op)
    ensures match authenticated(b,op) {
        Some(c)=>metric(op,Metric::Mac)*16==primitive::input(c).len() && metric(op,Metric::AuthBytes)==c.ad.len()+c.text.len(),
        None=>metric(op,Metric::Mac)==0 && metric(op,Metric::AuthBytes)==0
    } {
    if let Some(c)=authenticated(b,op) {primitive::chunks(c);}
}

pub type Weights=Seq<(Metric,nat)>;
pub open spec fn price(xs:Trace,ws:Weights)->nat decreases ws.len() {
    if ws.len()==0 {0}else{ws[0].1*charge(xs,ws[0].0)+price(xs,ws.skip(1))}
}
pub open spec fn branch(c:Class,u:Caps,ws:Weights)->nat decreases ws.len() {
    if ws.len()==0 {0}else{ws[0].1*limit(c,u,ws[0].0)+branch(c,u,ws.skip(1))}
}
pub proof fn replay_pricing(u:Caps)
    ensures ({
        let ws=seq![(Metric::ReplayReturn,1nat)];
        branch(Class::Replay,u,ws)==u.plain && branch(Class::Novel,u,ws)==0
    }) {
    let ws=seq![(Metric::ReplayReturn,1nat)];assert(ws.skip(1)=~=Seq::empty());
    reveal_with_fuel(branch,2);
    assert(ws[0].0==Metric::ReplayReturn && ws[0].1==1);
    assert(limit(Class::Replay,u,Metric::ReplayReturn)==u.plain);
    assert(limit(Class::Novel,u,Metric::ReplayReturn)==0);
    assert(1nat*u.plain==u.plain) by(nonlinear_arith);
}
pub proof fn budget(xs:Trace,u:Caps,ws:Weights)
    requires domain(xs,u),
    ensures price(xs,ws)<=count(xs,Class::Seal)*branch(Class::Seal,u,ws)+count(xs,Class::Novel)*branch(Class::Novel,u,ws)
                        +count(xs,Class::Replay)*branch(Class::Replay,u,ws),decreases ws.len() {
    if ws.len()>0 {
        let (m,a)=ws[0];bounded(xs,u,m);let tail=ws.skip(1);budget(xs,u,tail);
        let e=count(xs,Class::Seal);let n=count(xs,Class::Novel);let r=count(xs,Class::Replay);
        let E=limit(Class::Seal,u,m);let N=limit(Class::Novel,u,m);let R=limit(Class::Replay,u,m);
        let et=branch(Class::Seal,u,tail);let nt=branch(Class::Novel,u,tail);let rt=branch(Class::Replay,u,tail);
        assert(a*charge(xs,m)<=a*(e*E+n*N+r*R)) by(nonlinear_arith)
            requires charge(xs,m)<=e*E+n*N+r*R;
        assert(a*(e*E+n*N+r*R)+(e*et+n*nt+r*rt)==e*(a*E+et)+n*(a*N+nt)+r*(a*R+rt))
            by(nonlinear_arith);
    }
}
pub proof fn timed(p:o::Policy,b:b::Table,q:nat,u:Caps,ws:Weights,fixed:nat,turn:nat,seal:nat,open:nat)
    requires domain(events(p,b,Seq::empty(),None,q,q+2),u),
    ensures ({
        let xs=events(p,b,Seq::empty(),None,q,q+2);let e=count(xs,Class::Seal);
        let n=branch(Class::Novel,u,ws);let r=branch(Class::Replay,u,ws);let worst=if n>r{n}else{r};
        fixed+xs.len()*turn+e*seal+opens(xs)*open+price(xs,ws)
           <=fixed+(q+2)*turn+seal+q*open+branch(Class::Seal,u,ws)+q*worst
    }) {
    let xs=events(p,b,Seq::empty(),None,q,q+2);budget(xs,u,ws);schedule(p,b,Seq::empty(),None,q,q+2);
    let e=count(xs,Class::Seal);let n=count(xs,Class::Novel);let r=count(xs,Class::Replay);
    let E=branch(Class::Seal,u,ws);let N=branch(Class::Novel,u,ws);let R=branch(Class::Replay,u,ws);
    let worst=if N>R {N} else {R};
    assert(n*N<=n*worst) by(nonlinear_arith) requires N<=worst;
    assert(r*R<=r*worst) by(nonlinear_arith) requires R<=worst;
    assert(n*worst+r*worst==(n+r)*worst) by(nonlinear_arith);
    assert((n+r)*worst<=q*worst) by(nonlinear_arith) requires n+r<=q;
    assert(e*E<=E) by(nonlinear_arith) requires e<=1;
    assert(e*seal<=seal) by(nonlinear_arith) requires e<=1;
    assert(opens(xs)*open<=q*open) by(nonlinear_arith) requires opens(xs)<=q;
    assert(xs.len()*turn<=(q+2)*turn) by(nonlinear_arith) requires xs.len()<=q+2;
}

}
