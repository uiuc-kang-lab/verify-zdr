//! Count only locally answered, present, phase-permitted operands.
use vstd::prelude::*;
use crate::{machine::*,tester,work};
use roster::{duplex::Frame,stopped::History,work as primitive};
verus! {
pub open spec fn operation<S>(cs:Seq<Channel>,s:State<S>,cmd:Command)->Option<primitive::Op> {
    match cmd {
        Command::Submit(i,d,op) if i<cs.len() && i<s.phases.len()=>match op {
            Some(msg) if ready(s.phases[i as int],d)=>Some(primitive::Op::Seal(
                msg.query(cs[i as int].bit))),
            _=>None
        },
        _=>None
    }
}
pub proof fn witness<S>(cs:Seq<Channel>,s:State<S>,i:nat,d:Direction,op:Option<roster::selected::Send>)
    requires i<cs.len(),i<s.phases.len(),ready(s.phases[i as int],d),
    ensures ({
        let c=cs[i as int];let key=if d is Request {c.state.keys.unwrap().0}else{c.state.keys.unwrap().1};
        match operation(cs,s,Command::Submit(i,d,op)) {
            None=>seal(c,d,op).is_none() && op.is_none(),
            Some(primitive::Op::Seal(q))=>q.nonce==0 && q.ad.len()==0 && q.plaintext==op.unwrap().operand(c.bit)
                && seal(c,d,op)==Some(confined_boundary::packet_game::packet_frame(roster::wire_source::seal(key,q.plaintext))),
            _=>false,
        }
    }),
{}
pub open spec fn charge<S>(cs:Seq<Channel>,s:State<S>,cmd:Command,price:spec_fn(Command,primitive::Op)->nat)->nat {
    match operation(cs,s,cmd) {None=>0,Some(op)=>price(cmd,op)}
}
pub open spec fn scan<S>(x:Outside,h:History,open:bool,z:Driver<S>,s:State<S>,fuel:nat,price:spec_fn(Command,primitive::Op)->nat)->nat
    decreases fuel,
{
    if fuel==0 {0} else {match (z.choose)(s.local) {
        None=>0,Some(cmd)=>if intercept(x,z,s,cmd) {0} else {
            let cs=insert(x,public(h,open));charge(cs,s,cmd,price)+scan(x,h,open,z,step(cs,z,s,cmd),(fuel-1) as nat,price)
        }
    }}
}
pub open spec fn suffix<S>(x:Outside,h:History,open:bool,z:Driver<S>,c:Cut<S>,f:Frame,price:spec_fn(Command,primitive::Op)->nat)->nat {
    match c {Cut::End(_)=>0,Cut::Send(s,d,_,n)=>scan(x,h,open,z,publish(z,s,x.focus,d,f),n,price)}
}
pub open spec fn lane(i:nat,d:Direction)->spec_fn(Command,primitive::Op)->nat {
    |cmd:Command,_:primitive::Op| if cmd matches Command::Submit(j,e,_) && j==i && e==d {1nat}else{0nat}
}
pub open spec fn capacity(p:Phase,d:Direction)->nat {
    if p is Waiting || p is Request || (p is Response && d is Response) {1}else{0}
}
pub open spec fn left<S>(c:Cut<S>,i:nat,d:Direction)->nat {
    match c {Cut::End(_)=>0,Cut::Send(s,_,_,_)=>capacity(s.phases[i as int],d)}
}
pub open spec fn unit()->spec_fn(Command,primitive::Op)->nat {|_:Command,_:primitive::Op|1nat}
pub open spec fn primitive_price(m:primitive::Metric)->spec_fn(Command,primitive::Op)->nat {
    |_:Command,op:primitive::Op|primitive::metric(op,m)
}
pub proof fn one_step<S>(cs:Seq<Channel>,z:Driver<S>,s:State<S>,cmd:Command,i:nat,d:Direction)
    requires i<s.phases.len(),
    ensures step(cs,z,s,cmd).phases.len()==s.phases.len(),
        charge(cs,s,cmd,lane(i,d))+capacity(step(cs,z,s,cmd).phases[i as int],d)<=capacity(s.phases[i as int],d),
        charge(cs,s,cmd,unit())<=1,
{
    match cmd {Command::Launch(j)=>{},Command::Submit(j,e,op)=>{},Command::Local=>{}}
}
pub proof fn bound<S>(x:Outside,h:History,open:bool,z:Driver<S>,s:State<S>,fuel:nat,i:nat,d:Direction)
    requires i<s.phases.len(),i!=x.focus,x.focus<=x.other.len(),s.phases.len()==x.other.len()+1,
    ensures ({
        let c=seek(x,h,open,z,s,fuel);
        &&& scan(x,h,open,z,s,fuel,lane(i,d))+left(c,i,d)<=capacity(s.phases[i as int],d)
        &&& scan(x,h,open,z,s,fuel,unit())<=work::choices(x,h,open,z,s,fuel)
    }), decreases fuel,
{
    if fuel>0 {
        if let Some(cmd)=(z.choose)(s.local) {
            if !intercept(x,z,s,cmd) {
                let cs=insert(x,public(h,open));one_step(cs,z,s,cmd,i,d);
                bound(x,h,open,z,step(cs,z,s,cmd),(fuel-1) as nat,i,d);
            }
        }
    }
}
pub proof fn resumed<S>(x:Outside,h:History,open:bool,z:Driver<S>,cut:Cut<S>,f:Frame,i:nat,d:Direction)
    requires i<x.other.len()+1,i!=x.focus,x.focus<=x.other.len(),
        cut matches Cut::Send(s,_,_,_) ==> s.phases.len()==x.other.len()+1,
    ensures suffix(x,h,open,z,cut,f,lane(i,d))+left(tester::after(x,z,h,open,cut,f),i,d)<=left(cut,i,d),
        suffix(x,h,open,z,cut,f,unit())<=work::continuation(x,h,open,z,cut,f),
        tester::after(x,z,h,open,cut,f) matches Cut::Send(t,_,_,_) ==> t.phases.len()==x.other.len()+1,
{
    if let Cut::Send(s,e,_,n)=cut {
        let t=publish(z,s,x.focus,e,f);bound(x,h,open,z,t,n,i,d);ordered(x,h,open,z,t,n);
    }
}
// Pair of costs: operand selection; final observer reconstruction.
pub open spec fn costs<S>(x:Outside,h:History,z:Driver<S>,s:S,fuel:nat,req:Frame,resp:Frame,price:spec_fn(Command,primitive::Op)->nat)->(nat,nat) {
    let first=tester::before(x,z,s,fuel,h,true);let second=tester::after(x,z,h,true,first,req);
    let a=scan(x,h,true,z,initial(s,x.other.len()+1),fuel,price);
    let b=suffix(x,h,true,z,first,req,price);let c=suffix(x,h,true,z,second,resp,price);
    let final_scan=a+b+c;(a+b,final_scan)
}
pub proof fn total<S>(x:Outside,h:History,z:Driver<S>,s:S,fuel:nat,req:Frame,resp:Frame,i:nat,d:Direction,metric:primitive::Metric)
    requires i<x.other.len()+1,i!=x.focus,x.focus<=x.other.len(),
    ensures ({
        let q=costs(x,h,z,s,fuel,req,resp,lane(i,d));let all=costs(x,h,z,s,fuel,req,resp,unit());
        let p=primitive_price(metric);let f=tester::before(x,z,s,fuel,h,true);let t=tester::after(x,z,h,true,f,req);
        let a=scan(x,h,true,z,initial(s,x.other.len()+1),fuel,p);let b=suffix(x,h,true,z,f,req,p);let c=suffix(x,h,true,z,t,resp,p);
        let w=costs(x,h,z,s,fuel,req,resp,p);
        &&& q.0<=1 && q.1<=1 && q.0+q.1<=2
        &&& all.0+all.1<=2*fuel
        &&& w.0+w.1==2*a+2*b+c
    }),
{
    let start=initial(s,x.other.len()+1);let f=tester::before(x,z,s,fuel,h,true);let t=tester::after(x,z,h,true,f,req);
    bound(x,h,true,z,start,fuel,i,d);ordered(x,h,true,z,start,fuel);
    resumed(x,h,true,z,f,req,i,d);resumed(x,h,true,z,t,resp,i,d);work::path(x,h,true,z,s,fuel,req,resp);
}
// Remaining occupied or unopened direction slots outside the challenge.
pub open spec fn slots(ps:Seq<Phase>,focus:nat,n:nat)->nat decreases n {
    if n==0 {0}else{
        let j=(n-1) as nat;slots(ps,focus,j)+if j==focus {0nat}else{capacity(ps[j as int],Direction::Request)+capacity(ps[j as int],Direction::Response)}
    }
}
pub proof fn changed(ps:Seq<Phase>,focus:nat,n:nat,j:nat,p:Phase)
    requires n<=ps.len(),j<ps.len(),
    ensures slots(ps.update(j as int,p),focus,n)+
        (if j<n && j!=focus {capacity(ps[j as int],Direction::Request)+capacity(ps[j as int],Direction::Response)}else{0nat})
        == slots(ps,focus,n)+(if j<n && j!=focus {capacity(p,Direction::Request)+capacity(p,Direction::Response)}else{0nat}),
    decreases n,
{
    if n>0 {changed(ps,focus,(n-1) as nat,j,p);if j==n-1 {}}
}
pub proof fn initial_slots<S>(s:S,focus:nat,n:nat,size:nat)
    requires focus<size,n<=size,
    ensures slots(initial(s,size).phases,focus,n)==2*(if focus<n {(n-1) as nat}else{n}),decreases n,
{if n>0 {initial_slots(s,focus,(n-1) as nat,size);if focus==n-1 {}}}
pub open spec fn unused<S>(c:Cut<S>,focus:nat)->nat {
    match c {Cut::End(_)=>0,Cut::Send(s,_,_,_)=>slots(s.phases,focus,s.phases.len())}
}
pub proof fn whole<S>(x:Outside,h:History,open:bool,z:Driver<S>,s:State<S>,fuel:nat)
    requires x.focus<=x.other.len(),s.phases.len()==x.other.len()+1,
    ensures scan(x,h,open,z,s,fuel,unit())+unused(seek(x,h,open,z,s,fuel),x.focus)<=slots(s.phases,x.focus,s.phases.len()),
        scan(x,h,open,z,s,fuel,unit())<=work::choices(x,h,open,z,s,fuel),decreases fuel,
{
    if fuel>0 {if let Some(cmd)=(z.choose)(s.local) {if !intercept(x,z,s,cmd) {
        let cs=insert(x,public(h,open));let t=step(cs,z,s,cmd);inserted(x,public(h,open),public(h,open));
        match cmd {
            Command::Launch(i) if i<cs.len() && s.phases[i as int] is Waiting=> {
                changed(s.phases,x.focus,s.phases.len(),i,if cs[i as int].state.keys.is_some(){Phase::Request}else{Phase::Ended});
            },
            Command::Submit(i,d,op) if i<cs.len() && ready(s.phases[i as int],d)=> {
                changed(s.phases,x.focus,s.phases.len(),i,next(d));
            },
            _=>{}
        }
        whole(x,h,open,z,t,(fuel-1) as nat);
    }}}
}
pub proof fn whole_suffix<S>(x:Outside,h:History,z:Driver<S>,cut:Cut<S>,f:Frame)
    requires x.focus<=x.other.len(),cut matches Cut::Send(s,_,_,_) ==> s.phases.len()==x.other.len()+1,
    ensures suffix(x,h,true,z,cut,f,unit())+unused(tester::after(x,z,h,true,cut,f),x.focus)<=unused(cut,x.focus),
        suffix(x,h,true,z,cut,f,unit())<=work::continuation(x,h,true,z,cut,f),
        tester::after(x,z,h,true,cut,f) matches Cut::Send(t,_,_,_) ==> t.phases.len()==x.other.len()+1,
{
    if let Cut::Send(s,d,_,n)=cut {
        changed(s.phases,x.focus,s.phases.len(),x.focus,next(d));let t=publish(z,s,x.focus,d,f);
        whole(x,h,true,z,t,n);ordered(x,h,true,z,t,n);
    }
}
pub proof fn aggregate<S>(x:Outside,h:History,z:Driver<S>,s:S,fuel:nat,req:Frame,resp:Frame)
    requires x.focus<=x.other.len(),
    ensures ({
        let q=costs(x,h,z,s,fuel,req,resp,unit());let start=initial(s,x.other.len()+1);
        let closed=scan(x,h,false,z,start,fuel,unit());
        &&& q.0<=2*x.other.len() && q.1<=2*x.other.len() && q.0+q.1<=4*x.other.len()
        &&& q.0+q.1<=2*fuel
        &&& closed<=2*x.other.len() && closed<=fuel
        &&& tester::before(x,z,s,fuel,h,false) is End
    }),
{
    let start=initial(s,x.other.len()+1);initial_slots(s,x.focus,x.other.len()+1,x.other.len()+1);
    whole(x,h,false,z,start,fuel);ordered(x,h,false,z,start,fuel);work::budget(x,h,false,z,start,fuel);
    whole(x,h,true,z,start,fuel);ordered(x,h,true,z,start,fuel);
    let f=tester::before(x,z,s,fuel,h,true);whole_suffix(x,h,z,f,req);
    whole_suffix(x,h,z,tester::after(x,z,h,true,f,req),resp);work::path(x,h,true,z,s,fuel,req,resp);
}
pub open spec fn admitted<S>(z:Driver<S>)->bool {
    forall|s:S| #[trigger] (z.choose)(s) matches Some(Command::Submit(_,_,Some(msg))) ==> msg.valid()
}
pub open spec fn caps()->primitive::Caps {primitive::Caps{plain:61454,ad:0,body:0}}
pub open spec fn limit(m:primitive::Metric)->nat {primitive::limit(primitive::Class::Seal,caps(),m)}
pub proof fn capped_step<S>(cs:Seq<Channel>,s:State<S>,cmd:Command,m:primitive::Metric)
    requires cmd matches Command::Submit(_,_,Some(msg)) ==> msg.valid(),
    ensures charge(cs,s,cmd,primitive_price(m))<=charge(cs,s,cmd,unit())*limit(m),
{
    if let Some(op)=operation(cs,s,cmd) {
        let xs=seq![op];assert(xs[0]==op);assert(op is Seal);assert(xs.skip(1).len()==0);
        assert forall|i:int|0<=i<xs.len() implies #[trigger] primitive::valid_op(xs[i],caps()) by {assert(i==0);}
        primitive::bounded(xs,caps(),m);
        reveal_with_fuel(primitive::charge,2);reveal_with_fuel(primitive::count,2);
        assert(primitive::charge(xs,m)==primitive::metric(op,m));
        assert(primitive::count(xs,primitive::Class::Seal)==1);
        assert(primitive::count(xs,primitive::Class::Novel)==0);
        assert(primitive::count(xs,primitive::Class::Replay)==0);
        assert(primitive::metric(op,m)<=limit(m));assert(charge(cs,s,cmd,unit())==1);
    } else {
        assert(charge(cs,s,cmd,primitive_price(m))==0);
    }
}
pub proof fn capped_scan<S>(x:Outside,h:History,open:bool,z:Driver<S>,s:State<S>,fuel:nat,m:primitive::Metric)
    requires admitted(z),
    ensures scan(x,h,open,z,s,fuel,primitive_price(m))<=scan(x,h,open,z,s,fuel,unit())*limit(m), decreases fuel,
{
    if fuel>0 {if let Some(cmd)=(z.choose)(s.local) {if !intercept(x,z,s,cmd) {
        let cs=insert(x,public(h,open));let t=step(cs,z,s,cmd);let n=(fuel-1) as nat;
        capped_step(cs,s,cmd,m);capped_scan(x,h,open,z,t,n,m);
        assert((charge(cs,s,cmd,unit())+scan(x,h,open,z,t,n,unit()))*limit(m)==
            charge(cs,s,cmd,unit())*limit(m)+scan(x,h,open,z,t,n,unit())*limit(m)) by(nonlinear_arith);
    }}}
}
pub proof fn capped_suffix<S>(x:Outside,h:History,z:Driver<S>,cut:Cut<S>,f:Frame,m:primitive::Metric)
    requires admitted(z),
    ensures suffix(x,h,true,z,cut,f,primitive_price(m))<=suffix(x,h,true,z,cut,f,unit())*limit(m),
{
    if let Cut::Send(s,d,_,n)=cut {capped_scan(x,h,true,z,publish(z,s,x.focus,d,f),n,m);}
}
pub proof fn padded<S>(x:Outside,h:History,z:Driver<S>,s:S,fuel:nat,req:Frame,resp:Frame,m:primitive::Metric)
    requires x.focus<=x.other.len(),admitted(z),
    ensures ({
        let q=costs(x,h,z,s,fuel,req,resp,unit());let w=costs(x,h,z,s,fuel,req,resp,primitive_price(m));
        &&& w.0+w.1<=(q.0+q.1)*limit(m)
        &&& q.0+q.1<=4*x.other.len() && q.0+q.1<=2*fuel
    }),
{
    let start=initial(s,x.other.len()+1);let f=tester::before(x,z,s,fuel,h,true);let t=tester::after(x,z,h,true,f,req);
    capped_scan(x,h,true,z,start,fuel,m);capped_suffix(x,h,z,f,req,m);capped_suffix(x,h,z,t,resp,m);
    let a=scan(x,h,true,z,start,fuel,unit());let b=suffix(x,h,true,z,f,req,unit());let c=suffix(x,h,true,z,t,resp,unit());let l=limit(m);
    assert((a+b+a+b+c)*l==a*l+b*l+a*l+b*l+c*l) by(nonlinear_arith);aggregate(x,h,z,s,fuel,req,resp);
}

// Single-pass evaluator producing both the original decision cut and its work.
pub open spec fn instrumented<S>(x:Outside,h:History,open:bool,z:Driver<S>,s:State<S>,fuel:nat,price:spec_fn(Command,primitive::Op)->nat)->(Cut<S>,nat)
    decreases fuel,
{
    if fuel==0 {(Cut::End(s.local),0)} else {match (z.choose)(s.local) {
        None=>(Cut::End(s.local),0),
        Some(cmd)=>if intercept(x,z,s,cmd) {(Cut::Send(s,cmd->Submit_1,cmd->Submit_2,(fuel-1) as nat),0)}else{
            let channels=insert(x,public(h,open));let t=step(channels,z,s,cmd);
            let (cut,rest)=instrumented(x,h,open,z,t,(fuel-1) as nat,price);
            (cut,charge(channels,s,cmd,price)+rest)
        }
    }}
}
pub proof fn original<S>(x:Outside,h:History,open:bool,z:Driver<S>,s:State<S>,fuel:nat,price:spec_fn(Command,primitive::Op)->nat)
    requires x.focus<=x.other.len(),
    ensures instrumented(x,h,open,z,s,fuel,price)==(seek(x,h,open,z,s,fuel),scan(x,h,open,z,s,fuel,price)),
        scan(x,h,open,z,s,fuel,lane(x.focus,Direction::Request))==0,
        scan(x,h,open,z,s,fuel,lane(x.focus,Direction::Response))==0,decreases fuel,
{
    if fuel>0 {if let Some(cmd)=(z.choose)(s.local) {if !intercept(x,z,s,cmd) {
        let channels=insert(x,public(h,open));inserted(x,public(h,open),public(h,open));
        original(x,h,open,z,step(channels,z,s,cmd),(fuel-1) as nat,price);
    }}}
}
}
