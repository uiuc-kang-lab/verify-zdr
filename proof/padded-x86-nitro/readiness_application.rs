// Included alongside the stopped-reader and first-byte definitions.
use roster::{noise,support,traffic,two,workers as w};
use crate::{device_rows as dev,exposure as x,hybrid as h,normalized,overlap as z,prices,timed_issuer as t};

// Background events retain their order with the addressed read results.
// The selected tape and scheduler are fixed within one trial. Later calls
// receive the history actually returned by that execution.
pub enum Mark<T> { Other(T), Read(T,Route,ResultAtCut) }
pub type History<T> = Seq<Mark<T>>;
pub enum Move<T> { Stop, Other(T), Read(T,Probe) }
pub type Schedule<T> = spec_fn(History<T>)->Move<T>;
pub open spec fn walk<T>(act:Schedule<T>,past:History<T>,fuel:nat,actual:bool)->History<T> decreases fuel {
    if fuel==0 {past} else {match act(past) {
        Move::Stop=>past,
        Move::Other(v)=>walk(act,past.push(Mark::Other(v)),(fuel-1) as nat,actual),
        Move::Read(v,p)=>walk(act,past.push(Mark::Read(v,p.route,if actual{result(p.read)}else{predicted(p)})),
                             (fuel-1) as nat,actual),
    }}
}
// Stop certifying at the first difference or an unqualified probe. The two
// executions can select entirely different sockets and stopping times thereafter.
pub open spec fn first_charge<T>(act:Schedule<T>,past:History<T>,fuel:nat)->bool decreases fuel {
    fuel>0 && match act(past) {
        Move::Stop=>false,
        Move::Other(v)=>first_charge(act,past.push(Mark::Other(v)),(fuel-1) as nat),
        Move::Read(v,p)=>!admitted_probe(p) || raced(p)
            || first_charge(act,past.push(Mark::Read(v,p.route,predicted(p))),(fuel-1) as nat),
    }
}
proof fn matched<T>(act:Schedule<T>,past:History<T>,fuel:nat)
    requires !first_charge(act,past,fuel),
    ensures walk(act,past,fuel,true)==walk(act,past,fuel,false), decreases fuel,
{
    if fuel>0 {match act(past) {
        Move::Stop=>{},
        Move::Other(v)=>matched(act,past.push(Mark::Other(v)),(fuel-1) as nat),
        Move::Read(v,p)=>{
            first_byte(p);
            matched(act,past.push(Mark::Read(v,p.route,predicted(p))),(fuel-1) as nat);
        }
    }}
}

#[verifier::reject_recursive_types(T)]
pub struct Ticket<T> { pub weight:nat, pub schedule:Schedule<T>, pub fuel:nat }
#[verifier::reject_recursive_types(T)]
pub struct Group<T> { pub projected:History<T>, pub trials:Seq<Ticket<T>> }
pub open spec fn grouped<T>(g:Group<T>)->bool decreases g.trials.len() {
    g.trials.len()==0 || {
        let u=g.trials.last();
        walk(u.schedule,seq![],u.fuel,false)==g.projected
        && grouped(Group{projected:g.projected,trials:g.trials.drop_last()})
    }
}
pub open spec fn mass<T>(us:Seq<Ticket<T>>,f:spec_fn(Ticket<T>)->bool)->nat decreases us.len(){
    if us.len()==0{0}else{mass(us.drop_last(),f)+if f(us.last()){us.last().weight}else{0}}
}
pub open spec fn whole<T>()->spec_fn(Ticket<T>)->bool {|_:Ticket<T>|true}
pub open spec fn bad<T>()->spec_fn(Ticket<T>)->bool {|u:Ticket<T>|first_charge(u.schedule,seq![],u.fuel)}
pub open spec fn ballot<T>(test:spec_fn(History<T>)->bool)->spec_fn(Ticket<T>)->bool {
    |u:Ticket<T>|test(walk(u.schedule,seq![],u.fuel,true))
}
proof fn bucket<T>(v:History<T>,us:Seq<Ticket<T>>,test:spec_fn(History<T>)->bool)
    requires grouped(Group{projected:v,trials:us}),
    ensures ({
        let a=mass(us,ballot(test)); let b=if test(v){mass(us,whole::<T>())}else{0};
        traffic::dist(a,b)<=mass(us,bad::<T>())
    }),decreases us.len(),
{
    if us.len()>0 {
        let p=us.drop_last();let u=us.last();
        bucket(v,p,test);
        if !(bad::<T>())(u) {assert(walk(u.schedule,seq![],u.fuel,false)==v);matched(u.schedule,seq![],u.fuel);}
    }
}
pub open spec fn census<T>(gs:Seq<Group<T>>)->x::Census<History<T>> {
    gs.map(|_,g:Group<T>|x::Bin{observation:g.projected,mass:mass(g.trials,whole::<T>())})
}
pub open spec fn count<T>(gs:Seq<Group<T>>,f:spec_fn(Ticket<T>)->bool)->nat decreases gs.len(){
    if gs.len()==0 {0} else {count(gs.drop_last(),f)+mass(gs.last().trials,f)}
}
proof fn population<T>(gs:Seq<Group<T>>,test:spec_fn(History<T>)->bool)
    requires forall|i:int| 0<=i<gs.len() ==> grouped(#[trigger] gs[i]),
    ensures x::total(census(gs))==count(gs,whole::<T>()),
        traffic::dist(count(gs,ballot(test)),x::tally(census(gs),test))<=count(gs,bad::<T>()),
    decreases gs.len(),
{
    if gs.len()>0 {
        let p=gs.drop_last();let g=gs.last();
        assert(census(gs).drop_last() =~= census(p));
        assert(census(gs).last()==x::Bin{observation:g.projected,mass:mass(g.trials,whole::<T>())});
        assert forall|i:int| 0<=i<p.len() implies grouped(#[trigger] p[i]) by {assert(p[i]==gs[i]);}
        population(p,test);bucket(g.projected,g.trials,test);
    }
}

proof fn combine(a:nat,b:nat,u:nat,v:nat,ca:nat,cb:nat,lm:nat,rm:nat,scale:nat,outer:nat)
    requires traffic::dist(a,u)<=ca,traffic::dist(b,v)<=cb,
        scale*traffic::dist(rm*u,lm*v)<=outer,
    ensures scale*traffic::dist(rm*a,lm*b)<=outer+scale*(rm*ca+lm*cb),
{
    roster::continuation::scaled(a,u,rm);roster::continuation::scaled(b,v,lm);
    assert(rm*traffic::dist(a,u)<=rm*ca) by(nonlinear_arith) requires traffic::dist(a,u)<=ca;
    assert(lm*traffic::dist(b,v)<=lm*cb) by(nonlinear_arith) requires traffic::dist(b,v)<=cb;
    let correction=rm*ca+lm*cb;
    let lhs=traffic::dist(rm*a,lm*b);let rhs=traffic::dist(rm*u,lm*v);
    assert(lhs<=rhs+correction);
    assert(scale*lhs<=outer+scale*correction) by(nonlinear_arith)
        requires lhs<=rhs+correction,scale*rhs<=outer;
}

// The reference's two marginals are only the fallback histories. The actual
// tickets need no cross-arm pairing or common denominator.
pub proof fn application<P:noise::Primitives,A,S,T>(s:dev::Sources,a:A,p:z::Policy<S>,l:z::Tape<S>,r:z::Tape<S>,
    start:z::Joint<S>,n:nat,d:nat,caps:Seq<nat>,proj:x::Projection<S,History<T>>,test:spec_fn(History<T>)->bool,
    world:x::Fibers<History<T>>,k:nat,left:Seq<Group<T>>,right:Seq<Group<T>>)
    requires start.issuer.rows.len()==start.issuer.grants.len(),d>0,two::scale()>0,
        forall|v:S| t::supported(#[trigger] l(v)), forall|v:S| t::supported(#[trigger] r(v)),
        forall|v:S,j:t::TimedHistory| (p.vote)(v,j)==test(#[trigger] proj(v,j)),
        h::valid::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n),
        normalized::priced::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n,d,caps),
        forall|i:int| 0<=i<left.len() ==> grouped(#[trigger] left[i]),
        forall|i:int| 0<=i<right.len() ==> grouped(#[trigger] right[i]),
        count(left,whole::<T>())>0,count(right,whole::<T>())>0,x::joint_mass(s,world)>0,
        x::marginal(s,world,true,census(left),x::joint_mass(s,world),count(left,whole::<T>())),
        x::marginal(s,world,false,census(right),x::joint_mass(s,world),count(right,whole::<T>())),
    ensures ({
        let jm=x::joint_mass(s,world);let lm=count(left,whole::<T>());let rm=count(right,whole::<T>());
        let reference=|u:w::Rows|x::model::<P,_,_,_>(s,a,p,l,r,start,n,proj,u);
        let lost=dev::integrate(s,|u:w::Rows|z::risk(a,p,h::channels::<P>(dev::roster(s),u,true)+seq![],start,n,l,r));
        let cost=dev::integrate(s,|u:w::Rows|x::charge(world(u),reference(u),k));
        let price=dev::factor(s)*(support::mass(h::laws(dev::roster(s)))*prices::total(caps));
        d*jm*traffic::dist(rm*count(left,ballot(test)),lm*count(right,ballot(test)))
            <=lm*rm*(d*cost+k*(d*lost+price))
              +d*jm*(rm*count(left,bad::<T>())+lm*count(right,bad::<T>()))
    }),
{
    population(left,test);population(right,test);
    let cl=census(left);let cr=census(right);
    x::release::<P,_,_,_>(s,a,p,l,r,start,n,d,caps,proj,test,world,k,cl,cr);
    let reference=|u:w::Rows|x::model::<P,_,_,_>(s,a,p,l,r,start,n,proj,u);
    let lost=dev::integrate(s,|u:w::Rows|z::risk(a,p,h::channels::<P>(dev::roster(s),u,true)+seq![],start,n,l,r));
    let cost=dev::integrate(s,|u:w::Rows|x::charge(world(u),reference(u),k));
    let price=dev::factor(s)*(support::mass(h::laws(dev::roster(s)))*prices::total(caps));
    combine(count(left,ballot(test)),count(right,ballot(test)),x::tally(cl,test),x::tally(cr,test),
        count(left,bad::<T>()),count(right,bad::<T>()),x::total(cl),x::total(cr),d*x::joint_mass(s,world),
        x::total(cl)*x::total(cr)*(d*cost+k*(d*lost+price)));
}

// The fixture observer performs one request probe, stops on WouldBlock and
// records one more public event on a byte or EOF.
spec fn example(p:Probe)->Schedule<u8>{
    |past:History<u8>|if past.len()==0 {Move::Read(1,p)}
        else if past.len()==1 && past[0]!=Mark::Read(1,p.route,ResultAtCut::WouldBlock) {Move::Other(2)}
        else {Move::Stop}
}
proof fn exercise(p:Probe)
    requires admitted_probe(p),
    ensures ({
        let f=example(p);
        let a=walk(f,seq![],3,true);let b=walk(f,seq![],3,false);
        &&& a.len()==if result(p.read)==ResultAtCut::WouldBlock {1nat} else {2nat}
        &&& b.len()==if predicted(p)==ResultAtCut::WouldBlock {1nat} else {2nat}
        &&& first_charge(f,seq![],3)==(a!=b)
    }),
{
    first_byte(p);
    reveal_with_fuel(walk,4);reveal_with_fuel(first_charge,4);
    let a=seq![Mark::Read(1u8,p.route,result(p.read))];let b=seq![Mark::Read(1u8,p.route,predicted(p))];
    assert(a =~= Seq::<Mark<u8>>::empty().push(a[0]));
    assert(b =~= Seq::<Mark<u8>>::empty().push(b[0]));
    if a!=b {assert(a[0]!=b[0]);}
}
