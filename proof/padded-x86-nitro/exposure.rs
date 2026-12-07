//! Transfer the application comparison to paired, weighted exterior observations.
use vstd::prelude::*;
use roster::{finite,noise,product::rows,support,traffic,two,workers as w};
use crate::{device_rows as dev,hybrid as h,machine as m,normalized,overlap as z,prices,timed_issuer as t};
verus! {

pub struct Pair<T> { pub left:T, pub right:T }
pub struct World<T> { pub seen:Pair<T>, pub weight:nat }
pub type Worlds<T> = Seq<World<T>>;
pub type Fibers<T> = spec_fn(w::Rows)->Worlds<T>;

pub open spec fn unequal<T>(a:T,b:T)->nat { w::value(a!=b) }
// Match the two positive atoms of the signed difference with its two negative
// atoms. Both matchings are valid for every Boolean test of the observations.
pub open spec fn changes<T>(a:Pair<T>,b:Pair<T>)->nat {
    let same=unequal(a.left,b.left)+unequal(a.right,b.right);
    let cross=unequal(a.left,a.right)+unequal(b.left,b.right);
    if same<cross {same}else{cross}
}
pub proof fn paired<T>(a:Pair<T>,b:Pair<T>,f:spec_fn(T)->bool)
    ensures traffic::dist(w::value(f(a.left))+w::value(f(b.right)),
                          w::value(f(a.right))+w::value(f(b.left)))<=changes(a,b),
{}
// A single public predicate attains the charge for an individual pair of
// observations. Summing this local bound is valid for a common external test.
pub proof fn sharp<T>(a:Pair<T>,b:Pair<T>)->(f:spec_fn(T)->bool)
    ensures traffic::dist(w::value(f(a.left))+w::value(f(b.right)),
                   w::value(f(a.right))+w::value(f(b.left)))==changes(a,b),
{
    let f=|v:T|w::value(v==a.left)+w::value(v==b.right)>w::value(v==a.right)+w::value(v==b.left);
    assert(traffic::dist(w::value(f(a.left))+w::value(f(b.right)),
                         w::value(f(a.right))+w::value(f(b.left)))==changes(a,b));
    f
}
pub open spec fn weight<T>(xs:Worlds<T>)->nat decreases xs.len(){
    if xs.len()==0{0}else{weight(xs.drop_last())+xs.last().weight}
}
pub open spec fn count<T>(xs:Worlds<T>,f:spec_fn(T)->bool,left:bool)->nat decreases xs.len(){
    if xs.len()==0{0}else{
        let x=xs.last();count(xs.drop_last(),f,left)+x.weight*w::value(f(if left{x.seen.left}else{x.seen.right}))
    }
}
pub open spec fn changed<T>(xs:Worlds<T>,b:Pair<T>)->nat decreases xs.len(){
    if xs.len()==0{0}else{changed(xs.drop_last(),b)+xs.last().weight*changes(xs.last().seen,b)}
}
// A constant row-weight error has no effect when the reference observations coincide.
pub open spec fn charge<T>(xs:Worlds<T>,b:Pair<T>,scale:nat)->nat {
    changed(xs,b)+traffic::dist(weight(xs),scale)*unequal(b.left,b.right)
}
proof fn mul_bound(a:nat,b:nat,k:nat) requires a<=b,ensures k*a<=k*b,
{assert(k*a<=k*b) by(nonlinear_arith) requires a<=b;}
proof fn add_dist(a:nat,b:nat,c:nat,d:nat)
    ensures traffic::dist(a+c,b+d)<=traffic::dist(a,b)+traffic::dist(c,d),
{}
proof fn remove_offset(a:nat,b:nat,c:nat,d:nat)
    ensures traffic::dist(a,b)<=traffic::dist(a+c,b+d)+traffic::dist(c,d),
{}
proof fn distribute(k:nat,a:nat,b:nat) ensures k*(a+b)==k*a+k*b,(a+b)*k==a*k+b*k,
{assert(k*(a+b)==k*a+k*b && (a+b)*k==a*k+b*k) by(nonlinear_arith);}
pub proof fn fiber<T>(xs:Worlds<T>,b:Pair<T>,f:spec_fn(T)->bool,k:nat)
    ensures traffic::dist(count(xs,f,true)+k*w::value(f(b.right)),count(xs,f,false)+k*w::value(f(b.left)))<=charge(xs,b,k),
    decreases xs.len(),
{
    let l=w::value(f(b.left));let r=w::value(f(b.right));let n=weight(xs);
    let x=count(xs,f,true);let y=count(xs,f,false);
    if xs.len()>0 {
        let p=xs.drop_last();let last=xs.last();let m=last.weight;
        fiber(p,b,f,weight(p));paired(last.seen,b,f);
        let a=w::value(f(last.seen.left));let c=w::value(f(last.seen.right));
        let before=weight(p);let prevx=count(p,f,true);let prevy=count(p,f,false);
        assert(traffic::dist(before,before)==0);
        assert(traffic::dist(before,before)*unequal(b.left,b.right)==0) by(nonlinear_arith)
            requires traffic::dist(before,before)==0;
        assert(charge(p,b,before)==changed(p,b));
        roster::continuation::scaled(a+r,c+l,m);mul_bound(traffic::dist(a+r,c+l),changes(last.seen,b),m);
        add_dist(prevx+before*r,prevy+before*l,m*(a+r),m*(c+l));
        distribute(m,a,r);distribute(m,c,l);distribute(r,before,m);distribute(l,before,m);
        assert(x+n*r==prevx+before*r+m*(a+r));
        assert(y+n*l==prevy+before*l+m*(c+l));
    }
    assert(traffic::dist(x+n*r,y+n*l)<=changed(xs,b));
    if f(b.left)==f(b.right) {
        assert(l==r);
    } else if f(b.left) {
        assert(l==1 && r==0 && unequal(b.left,b.right)==1);
    } else {assert(l==0 && r==1 && unequal(b.left,b.right)==1);}

}

// Index the residual padding, recording the exterior observations on the original
// complete device tape. The observer may see failures or timing that depend on it.
pub type TapeViews<T> = spec_fn(Seq<u8>)->Pair<T>;
pub open spec fn padding_tape(rule:dev::Skip,b:Seq<u8>,e:Seq<u8>,d:nat,i:nat)->Seq<u8>{
    dev::pack(rule,dev::Draws{stat:b,eph:e,padding:finite::bytes(i,d)})
}
pub open spec fn samples<T>(n:nat,obs:spec_fn(nat)->Pair<T>)->Worlds<T>{
    Seq::new(n,|i:int|World{seen:obs(i as nat),weight:1})
}
proof fn sample_count<T>(n:nat,obs:spec_fn(nat)->Pair<T>,f:spec_fn(T)->bool,left:bool)
    ensures ({
        let yes=|i:nat|f(if left{obs(i).left}else{obs(i).right});
        count(samples(n,obs),f,left)==Set::<nat>::range(0,n).filter(yes).len() && weight(samples(n,obs))==n
    }),decreases n,
{
    let yes=|i:nat|f(if left{obs(i).left}else{obs(i).right});
    let all=Set::<nat>::range(0,n);
    vstd::set_lib::range_set_properties::<nat>(0,n);
    if n>0 {
        let i=(n-1) as nat;sample_count(i,obs,f,left);
        let prev=Set::<nat>::range(0,i);
        vstd::set_lib::range_set_properties::<nat>(0,i);
        assert(samples(n,obs).drop_last() =~= samples(i,obs));
        if yes(i) {assert(all.filter(yes) =~= prev.filter(yes).insert(i));}
        else {assert(all.filter(yes) =~= prev.filter(yes));}
    } else {assert(all.filter(yes) =~= Set::empty());}
}

pub proof fn tape_fiber<T>(rule:dev::Skip,b:Seq<u8>,e:Seq<u8>,d:nat,obs:TapeViews<T>,f:spec_fn(T)->bool,left:bool)
    requires b.len()==32,e.len()==32,
    ensures ({
        let worlds=samples(finite::power(256,d),|i:nat|obs(padding_tape(rule,b,e,d,i)));
        let test=|v:dev::Draws|{
            let pair=obs(dev::pack(rule,v));v.stat==b && v.eph==e && f(if left{pair.left}else{pair.right})
        };
        weight(worlds)==finite::power(256,d) && count(worlds,f,left)==dev::test_count(rule,d,test)
    }),
{
    let n=finite::power(256,d);
    let tape=|i:nat|padding_tape(rule,b,e,d,i);let at=|i:nat|obs(tape(i));
    let vote=|p:Pair<T>|f(if left{p.left}else{p.right});
    let yes=|i:nat|vote(at(i));let from=dev::ranks(d).filter(yes);
    let test=|v:dev::Draws|v.stat==b && v.eph==e && vote(obs(dev::pack(rule,v)));
    let at_rank=|k:nat|dev::unpack(rule,finite::bytes(k,64+d),d);
    let to=dev::ranks(64+d).filter(|k:nat|test(at_rank(k)));
    let index=|i:nat|finite::rank(tape(i));
    vstd::set_lib::range_set_properties::<nat>(0,n);
    vstd::set_lib::range_set_properties::<nat>(0,finite::power(256,64+d));
    assert forall|i:nat|from.contains(i) implies to.contains(#[trigger] index(i)) && finite::rank(at_rank(index(i)).padding)==i by {
        dev::forward(rule,b,e,d,i);finite::byte_roundtrip(tape(i));
    }
    assert forall|i:nat,j:nat|from.contains(i) && from.contains(j) && i!=j implies #[trigger] index(i)!=#[trigger] index(j) by {}
    assert(from.map(index) =~= to) by {
        assert forall|k:nat|from.map(index).contains(k)==to.contains(k) by {
            from.lemma_map_contains(index,k);
            if to.contains(k) {
                let v=at_rank(k);let i=finite::rank(v.padding);
                finite::rank_roundtrip(k,64+d);dev::reverse(rule,finite::bytes(k,64+d),d);
                assert(v==dev::Draws{stat:b,eph:e,padding:finite::bytes(i,d)});
                assert(tape(i)==finite::bytes(k,64+d));assert(from.contains(i));assert(index(i)==k);
            }
        }
    }
    vstd::set_lib::lemma_map_size(from,to,index);sample_count(n,at,f,left);
    assert(yes =~= (|i:nat|f(if left{at(i).left}else{at(i).right})));
    assert(to =~= dev::ranks(64+d).filter(|k:nat|test(dev::unpack(rule,finite::bytes(k,64+d),d))));
    assert(at =~= (|i:nat|obs(padding_tape(rule,b,e,d,i))));
    assert(weight(samples(n,at))==n);
    assert(count(samples(n,at),f,left)==from.len());
    assert(dev::test_count(rule,d,test)==to.len());
    assert(from.len()==to.len());
    assert(test =~= (|v:dev::Draws|{
        let pair=obs(dev::pack(rule,v));v.stat==b && v.eph==e && f(if left{pair.left}else{pair.right})
    }));
}

proof fn affine_sum(n:nat,f:spec_fn(nat)->nat,g:spec_fn(nat)->nat,v:spec_fn(nat)->nat,k:nat)
    requires forall|i:nat|i<n ==> #[trigger] v(i)==f(i)+k*g(i),
    ensures finite::sum(n,v)==finite::sum(n,f)+k*finite::sum(n,g),decreases n,
{
    if n>0 {
        let i=(n-1) as nat;affine_sum(i,f,g,v,k);
        assert(v(i)==f(i)+k*g(i));
        assert(k*finite::sum(n,g)==k*finite::sum(i,g)+k*g(i)) by(nonlinear_arith)
            requires finite::sum(n,g)==finite::sum(i,g)+g(i);
    } else {assert(k*finite::sum(n,g)==0) by(nonlinear_arith) requires finite::sum(n,g)==0;}
}
proof fn affine(ws:w::Workers,a:w::Values,b:w::Values,v:w::Values,k:nat)
    requires forall|u:w::Rows| #[trigger] v(u)==a(u)+k*b(u),
    ensures w::integrate(ws,v)==w::integrate(ws,a)+k*w::integrate(ws,b),decreases ws.len(),
{
    if ws.len()>0 {
        let last=ws.last();let p=last.law;let av=w::fold(last,a);let bv=w::fold(last,b);let vv=w::fold(last,v);
        assert forall|u:w::Rows| #[trigger] vv(u)==av(u)+k*bv(u) by {
            let f=rows::terms(p,|j:nat|a(u.push(j)));let g=rows::terms(p,|j:nat|b(u.push(j)));
            let val=rows::terms(p,|j:nat|v(u.push(j)));
            assert forall|j:nat|j<rows::size(p) implies #[trigger] val(j)==f(j)+k*g(j) by {
                assert(val(j)==f(j)+k*g(j)) by(nonlinear_arith)
                    requires val(j)==rows::weight(p,j)*v(u.push(j)),f(j)==rows::weight(p,j)*a(u.push(j)),
                       g(j)==rows::weight(p,j)*b(u.push(j)),v(u.push(j))==a(u.push(j))+k*b(u.push(j));
            }
            affine_sum(rows::size(p),f,g,val,k);
        }
        affine(ws.drop_last(),av,bv,vv,k);
    }
}

pub proof fn transfer<T>(s:dev::Sources,world:Fibers<T>,reference:spec_fn(w::Rows)->Pair<T>,f:spec_fn(T)->bool,k:nat)
    ensures ({
        let x=dev::integrate(s,|u:w::Rows|count(world(u),f,true));
        let y=dev::integrate(s,|u:w::Rows|count(world(u),f,false));
        let l=dev::integrate(s,|u:w::Rows|w::value(f(reference(u).left)));
        let r=dev::integrate(s,|u:w::Rows|w::value(f(reference(u).right)));
        traffic::dist(x,y)<=dev::integrate(s,|u:w::Rows|charge(world(u),reference(u),k))+k*traffic::dist(l,r)
    }),
{
    let ws=h::laws(dev::roster(s));let m=dev::factor(s);
    let x=|u:w::Rows|count(world(u),f,true);let y=|u:w::Rows|count(world(u),f,false);
    let l=|u:w::Rows|w::value(f(reference(u).left));let r=|u:w::Rows|w::value(f(reference(u).right));
    let q=|u:w::Rows|charge(world(u),reference(u),k);
    let plus=|u:w::Rows|x(u)+k*r(u);let minus=|u:w::Rows|y(u)+k*l(u);
    assert forall|u:w::Rows|traffic::dist(1*plus(u),1*minus(u))<=#[trigger] q(u) by {fiber(world(u),reference(u),f,k);}
    w::integrals::gather(ws,plus,minus,q,1);affine(ws,x,r,plus,k);affine(ws,y,l,minus,k);
    let a=w::integrate(ws,x);let b=w::integrate(ws,y);let c=w::integrate(ws,l);let e=w::integrate(ws,r);let cost=w::integrate(ws,q);
    remove_offset(a,b,k*e,k*c);roster::continuation::scaled(e,c,k);
    assert(traffic::dist(a,b)<=cost+k*traffic::dist(c,e));
    dev::roster_mass(s,x);dev::roster_mass(s,y);dev::roster_mass(s,l);dev::roster_mass(s,r);dev::roster_mass(s,q);
    roster::continuation::scaled(a,b,m);roster::continuation::scaled(c,e,m);
    mul_bound(traffic::dist(a,b),cost+k*traffic::dist(c,e),m);
    assert(m*(cost+k*traffic::dist(c,e))==m*cost+k*(m*traffic::dist(c,e))) by(nonlinear_arith);

}

// A release may supply two separately weighted transcript distributions. Their
// denominators need not match the comparison's joint experiment or each other.
pub struct Bin<T> {pub observation:T,pub mass:nat}
pub type Census<T> = Seq<Bin<T>>;
pub open spec fn contains_observation<T>(bins:Census<T>,x:T)->bool {
    exists|i:int|0<=i<bins.len() && #[trigger] bins[i].observation==x
}
pub open spec fn distinct<T>(bins:Census<T>)->bool {
    forall|i:int,j:int|0<=i<j<bins.len() ==> #[trigger] bins[i].observation!=#[trigger] bins[j].observation
}
pub open spec fn tally<T>(bins:Census<T>,f:spec_fn(T)->bool)->nat decreases bins.len(){
    if bins.len()==0 {0}else{tally(bins.drop_last(),f)+if f(bins.last().observation){bins.last().mass}else{0}}
}
pub open spec fn exterior<T>(s:dev::Sources,world:Fibers<T>,left:bool,f:spec_fn(T)->bool)->nat {
    dev::integrate(s,|u:w::Rows|count(world(u),f,left))
}
pub open spec fn marginal<T>(s:dev::Sources,world:Fibers<T>,left:bool,bins:Census<T>,joint:nat,arm:nat)->bool{
    &&& distinct(bins)
    &&& forall|i:int|0<=i<bins.len() ==> joint*(#[trigger] bins[i]).mass==
        arm*exterior(s,world,left,|x:T|x==bins[i].observation)
}
proof fn has_last<T>(bins:Census<T>,x:T)
    requires bins.len()>0,distinct(bins),
    ensures contains_observation(bins,x)==(contains_observation(bins.drop_last(),x)||x==bins.last().observation),
        x==bins.last().observation ==> !contains_observation(bins.drop_last(),x),
{
    let p=bins.drop_last();
    if contains_observation(bins,x) {let i=choose|i:int|0<=i<bins.len() && #[trigger] bins[i].observation==x;
        if i<p.len(){assert(p[i]==bins[i]);}}
    if contains_observation(p,x){let i=choose|i:int|0<=i<p.len() && #[trigger] p[i].observation==x;
        assert(p[i]==bins[i]);assert(bins.last()==bins[bins.len()-1]);}
    if x==bins.last().observation {assert(bins[bins.len()-1].observation==x);}
}
proof fn split_count<T>(xs:Worlds<T>,left:bool,bins:Census<T>,f:spec_fn(T)->bool)
    requires bins.len()>0,distinct(bins),
    ensures ({
        let p=bins.drop_last();let b=bins.last();
        count(xs,|x:T|contains_observation(bins,x)&&f(x),left)==count(xs,|x:T|contains_observation(p,x)&&f(x),left)+
            w::value(f(b.observation))*count(xs,|x:T|x==b.observation,left)
    }),decreases xs.len(),
{
    let p=bins.drop_last();let obj=bins.last().observation;let k=w::value(f(obj));
    let all=|x:T|contains_observation(bins,x)&&f(x);let pre=|x:T|contains_observation(p,x)&&f(x);let hit=|x:T|x==obj;
    if xs.len()>0 {
        let prev=xs.drop_last();let v=xs.last();let x=if left{v.seen.left}else{v.seen.right};
        has_last(bins,x);split_count(prev,left,bins,f);
        assert(count(prev,all,left)==count(prev,pre,left)+k*count(prev,hit,left));
        assert(w::value(all(x))==w::value(pre(x))+k*w::value(hit(x))) by {
            if f(obj) {} else {}
        }
        assert(count(xs,all,left)==count(prev,all,left)+v.weight*w::value(all(x)));
        assert(count(xs,pre,left)==count(prev,pre,left)+v.weight*w::value(pre(x)));
        assert(count(xs,hit,left)==count(prev,hit,left)+v.weight*w::value(hit(x)));
        assert(count(xs,all,left)==count(xs,pre,left)+k*count(xs,hit,left)) by(nonlinear_arith)
            requires count(xs,all,left)==count(prev,all,left)+v.weight*w::value(all(x)),
                count(xs,pre,left)==count(prev,pre,left)+v.weight*w::value(pre(x)),
                count(xs,hit,left)==count(prev,hit,left)+v.weight*w::value(hit(x)),
                count(prev,all,left)==count(prev,pre,left)+k*count(prev,hit,left),
                w::value(all(x))==w::value(pre(x))+k*w::value(hit(x));
    } else {
        assert(k*count(xs,hit,left)==0) by(nonlinear_arith) requires count(xs,hit,left)==0;
    }
}
pub proof fn physical_affine(s:dev::Sources,a:w::Values,b:w::Values,v:w::Values,k:nat)
    requires forall|u:w::Rows| #[trigger] v(u)==a(u)+k*b(u),
    ensures dev::integrate(s,v)==dev::integrate(s,a)+k*dev::integrate(s,b),
{
    let ws=h::laws(dev::roster(s));let m=dev::factor(s);
    affine(ws,a,b,v,k);dev::roster_mass(s,v);dev::roster_mass(s,a);dev::roster_mass(s,b);
    assert(m*w::integrate(ws,v)==m*w::integrate(ws,a)+k*(m*w::integrate(ws,b))) by(nonlinear_arith)
        requires w::integrate(ws,v)==w::integrate(ws,a)+k*w::integrate(ws,b);
}
pub proof fn prefix_tally<T>(s:dev::Sources,world:Fibers<T>,left:bool,bins:Census<T>,joint:nat,arm:nat,f:spec_fn(T)->bool)
    requires distinct(bins), forall|i:int|0<=i<bins.len() ==> joint*(#[trigger] bins[i]).mass==
        arm*exterior(s,world,left,|x:T|x==bins[i].observation),
    ensures joint*tally(bins,f)==arm*exterior(s,world,left,|x:T|contains_observation(bins,x)&&f(x)),decreases bins.len(),
{
    let v=|u:w::Rows|count(world(u),|x:T|contains_observation(bins,x)&&f(x),left);
    if bins.len()>0{
        let p=bins.drop_last();let obj=bins.last().observation;
        assert forall|i:int,j:int|0<=i<j<p.len() implies #[trigger] p[i].observation!=#[trigger] p[j].observation by {
            assert(p[i]==bins[i] && p[j]==bins[j]);
        }
        assert forall|i:int|0<=i<p.len() implies joint*(#[trigger] p[i]).mass==arm*exterior(s,world,left,|x:T|x==p[i].observation) by {
            assert(p[i]==bins[i]);assert((|x:T|x==p[i].observation) =~= (|x:T|x==bins[i].observation));
        }
        prefix_tally(s,world,left,p,joint,arm,f);
        let prev=|u:w::Rows|count(world(u),|x:T|contains_observation(p,x)&&f(x),left);
        let last=|u:w::Rows|count(world(u),|x:T|x==obj,left);
        let k=w::value(f(obj));
        assert forall|u:w::Rows| #[trigger] v(u)==prev(u)+k*last(u) by {split_count(world(u),left,bins,f);}
        physical_affine(s,prev,last,v,k);
        assert(joint*bins.last().mass==arm*dev::integrate(s,last)) by {
            assert(bins.last()==bins[bins.len()-1]);
            assert((|x:T|x==obj) =~= (|x:T|x==bins[bins.len()-1].observation));
        }
        assert(joint*tally(p,f)==arm*dev::integrate(s,prev));
        if f(obj) {
            distribute(joint,tally(p,f),bins.last().mass);distribute(arm,dev::integrate(s,prev),dev::integrate(s,last));
        } else {
            assert(tally(bins,f)==tally(p,f));
            assert(dev::integrate(s,v)==dev::integrate(s,prev));
        }
        assert(joint*tally(bins,f)==arm*dev::integrate(s,v));
    }else{
        let zero=|u:w::Rows|0nat;
        assert forall|u:w::Rows| #[trigger] v(u)==0 by {empty_count(world(u),left,|x:T|contains_observation(bins,x)&&f(x));}
        assert(v =~= zero);
        physical_affine(s,zero,zero,zero,1);
        assert(dev::integrate(s,v)==0);
        assert(joint*tally(bins,f)==arm*dev::integrate(s,v)) by(nonlinear_arith)
            requires dev::integrate(s,v)==0,tally(bins,f)==0;
    }
    assert(dev::integrate(s,v)==exterior(s,world,left,|x:T|contains_observation(bins,x)&&f(x)));
}
proof fn empty_count<T>(xs:Worlds<T>,left:bool,f:spec_fn(T)->bool)
    requires forall|x:T| !(#[trigger] f(x)),
    ensures count(xs,f,left)==0,decreases xs.len(),
{if xs.len()>0 {empty_count(xs.drop_last(),left,f);}}

proof fn missing<T>(xs:Worlds<T>,left:bool,inside:spec_fn(T)->bool,f:spec_fn(T)->bool)
    ensures count(xs,inside,left)+count(xs,|x:T|!inside(x),left)==weight(xs),
        traffic::dist(count(xs,f,left),count(xs,|x:T|inside(x)&&f(x),left))<=count(xs,|x:T|!inside(x),left),
    decreases xs.len(),
{
    if xs.len()>0 {
        let p=xs.drop_last();let last=xs.last();let m=last.weight;let x=if left{last.seen.left}else{last.seen.right};
        let rest=|x:T|!inside(x);let both=|x:T|inside(x)&&f(x);
        missing(p,left,inside,f);
        let a=w::value(f(x));let b=w::value(both(x));let c=w::value(rest(x));
        assert(traffic::dist(a,b)<=c);
        roster::continuation::scaled(a,b,m);mul_bound(traffic::dist(a,b),c,m);
        add_dist(count(p,f,left),count(p,both,left),m*a,m*b);
        if inside(x) {} else {}
    }
}
pub proof fn marginal_votes<T>(s:dev::Sources,world:Fibers<T>,left:bool,bins:Census<T>,joint:nat,arm:nat,f:spec_fn(T)->bool)
    requires marginal(s,world,left,bins,joint,arm),arm==total(bins),arm>0,joint==joint_mass(s,world),
    ensures joint*tally(bins,f)==arm*exterior(s,world,left,f),
{
    let yes=|_:T|true;let inside=|x:T|contains_observation(bins,x);let both=|x:T|inside(x)&&f(x);
    let inrows=|u:w::Rows|count(world(u),inside,left);let out=|u:w::Rows|count(world(u),|x:T|!inside(x),left);
    let all=|u:w::Rows|weight(world(u));let a=|u:w::Rows|count(world(u),f,left);let b=|u:w::Rows|count(world(u),both,left);
    assert forall|u:w::Rows| #[trigger] all(u)==inrows(u)+1*out(u) by {missing(world(u),left,inside,f);}
    physical_affine(s,inrows,out,all,1);prefix_tally(s,world,left,bins,joint,arm,yes);
    assert(inside =~= (|x:T|contains_observation(bins,x)&&yes(x)));
    assert(dev::integrate(s,inrows)==joint) by(nonlinear_arith)
        requires joint*arm==arm*dev::integrate(s,inrows),arm>0;
    assert(dev::integrate(s,out)==0);
    let ws=h::laws(dev::roster(s));let m=dev::factor(s);
    assert forall|u:w::Rows|traffic::dist(1*a(u),1*b(u))<=#[trigger] out(u) by {missing(world(u),left,inside,f);}
    w::integrals::gather(ws,a,b,out,1);
    dev::roster_mass(s,a);dev::roster_mass(s,b);dev::roster_mass(s,out);
    roster::continuation::scaled(w::integrate(ws,a),w::integrate(ws,b),m);
    mul_bound(traffic::dist(w::integrate(ws,a),w::integrate(ws,b)),w::integrate(ws,out),m);
    assert(dev::integrate(s,a)==dev::integrate(s,b));
    prefix_tally(s,world,left,bins,joint,arm,f);
    assert(both =~= (|x:T|contains_observation(bins,x)&&f(x)));
}

pub type Projection<S,T> = spec_fn(S,t::TimedHistory)->T;
pub open spec fn model<P:noise::Primitives,A,S,T>(s:dev::Sources,a:A,p:z::Policy<S>,l:z::Tape<S>,r:z::Tape<S>,
    start:z::Joint<S>,n:nat,proj:Projection<S,T>,u:w::Rows)->Pair<T>{
    let cs=|bit:bool|h::channels::<P>(dev::roster(s),u,bit)+seq![];
    let left=m::run(cs(true),z::driver(a,false,p,l),m::initial(start,cs(true).len()),n);
    let right=m::run(cs(false),z::driver(a,true,p,r),m::initial(start,cs(false).len()),n);
    Pair{left:proj(left.packet,left.issuer.history),right:proj(right.packet,right.issuer.history)}
}

pub proof fn application<P:noise::Primitives,A,S,T>(s:dev::Sources,a:A,p:z::Policy<S>,l:z::Tape<S>,r:z::Tape<S>,
    start:z::Joint<S>,n:nat,d:nat,caps:Seq<nat>,proj:Projection<S,T>,f:spec_fn(T)->bool,world:Fibers<T>,k:nat)
    requires start.issuer.rows.len()==start.issuer.grants.len(),d>0,two::scale()>0,
        forall|v:S| t::supported(#[trigger] l(v)), forall|v:S| t::supported(#[trigger] r(v)),
        forall|v:S,h:t::TimedHistory| (p.vote)(v,h)==f(#[trigger] proj(v,h)),
        h::valid::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n),
        normalized::priced::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n,d,caps),
    ensures ({
        let reference=|u:w::Rows|model::<P,_,_,_>(s,a,p,l,r,start,n,proj,u);
        let lost=dev::integrate(s,|u:w::Rows|z::risk(a,p,h::channels::<P>(dev::roster(s),u,true)+seq![],start,n,l,r));
        d*traffic::dist(dev::integrate(s,|u:w::Rows|count(world(u),f,true)),dev::integrate(s,|u:w::Rows|count(world(u),f,false)))
            <=d*dev::integrate(s,|u:w::Rows|charge(world(u),reference(u),k))+k*(d*lost+dev::factor(s)*(support::mass(h::laws(dev::roster(s)))*prices::total(caps)))
    }),
{
    let reference=|u:w::Rows|model::<P,_,_,_>(s,a,p,l,r,start,n,proj,u);
    transfer(s,world,reference,f,k);dev::application::<P,_,_>(s,a,p,l,r,start,n,d,caps);
    let cs=|u:w::Rows,bit:bool|h::channels::<P>(dev::roster(s),u,bit)+seq![];
    let lobs=|u:w::Rows|w::value(f(reference(u).left));let robs=|u:w::Rows|w::value(f(reference(u).right));
    assert(lobs =~= (|u:w::Rows|h::vote(cs(u,true),z::driver(a,false,p,l),start,n)));
    assert(robs =~= (|u:w::Rows|h::vote(cs(u,false),z::driver(a,true,p,r),start,n)));
    let lost=dev::integrate(s,|u:w::Rows|z::risk(a,p,cs(u,true),start,n,l,r));
    assert((|u:w::Rows|z::risk(a,p,cs(u,true),start,n,l,r)) =~=
        (|u:w::Rows|z::risk(a,p,h::channels::<P>(dev::roster(s),u,true)+seq![],start,n,l,r)));
    let cost=dev::integrate(s,|u:w::Rows|charge(world(u),reference(u),k));
    let x=dev::integrate(s,|u:w::Rows|count(world(u),f,true));let y=dev::integrate(s,|u:w::Rows|count(world(u),f,false));
    let lval=dev::integrate(s,lobs);let rval=dev::integrate(s,robs);
    let price=dev::factor(s)*(support::mass(h::laws(dev::roster(s)))*prices::total(caps));
    mul_bound(traffic::dist(x,y),cost+k*traffic::dist(lval,rval),d);
    mul_bound(d*traffic::dist(lval,rval),d*lost+price,k);
    assert(d*(cost+k*traffic::dist(lval,rval))==d*cost+k*(d*traffic::dist(lval,rval))) by(nonlinear_arith);
    assert(d*traffic::dist(x,y)<=d*cost+k*(d*lost+price));
}
pub open spec fn total<T>(bins:Census<T>)->nat {tally(bins,|_:T|true)}
pub open spec fn joint_mass<T>(s:dev::Sources,world:Fibers<T>)->nat {
    dev::integrate(s,|u:w::Rows|weight(world(u)))
}
// Clear all three denominators. This statement compares the two separate
// deployment censuses directly, even if they use different integer weights.
pub proof fn release<P:noise::Primitives,A,S,T>(s:dev::Sources,a:A,p:z::Policy<S>,l:z::Tape<S>,r:z::Tape<S>,
    start:z::Joint<S>,n:nat,d:nat,caps:Seq<nat>,proj:Projection<S,T>,f:spec_fn(T)->bool,world:Fibers<T>,k:nat,
    left:Census<T>,right:Census<T>)
    requires start.issuer.rows.len()==start.issuer.grants.len(),d>0,two::scale()>0,
        forall|v:S| t::supported(#[trigger] l(v)), forall|v:S| t::supported(#[trigger] r(v)),
        forall|v:S,h:t::TimedHistory| (p.vote)(v,h)==f(#[trigger] proj(v,h)),
        h::valid::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n),
        normalized::priced::<P,_>(dev::roster(s),seq![],z::driver(a,true,p,r),start,n,d,caps),
        joint_mass(s,world)>0,total(left)>0,total(right)>0,
        marginal(s,world,true,left,joint_mass(s,world),total(left)),
        marginal(s,world,false,right,joint_mass(s,world),total(right)),
    ensures ({
        let reference=|u:w::Rows|model::<P,_,_,_>(s,a,p,l,r,start,n,proj,u);
        let lost=dev::integrate(s,|u:w::Rows|z::risk(a,p,h::channels::<P>(dev::roster(s),u,true)+seq![],start,n,l,r));
        let charge=dev::integrate(s,|u:w::Rows|charge(world(u),reference(u),k));
        let price=dev::factor(s)*(support::mass(h::laws(dev::roster(s)))*prices::total(caps));
        d*joint_mass(s,world)*traffic::dist(total(right)*tally(left,f),total(left)*tally(right,f))
            <=total(left)*total(right)*(d*charge+k*(d*lost+price))
    }),
{
    application::<P,_,_,_>(s,a,p,l,r,start,n,d,caps,proj,f,world,k);
    let lm=total(left);let rm=total(right);let jm=joint_mass(s,world);
    marginal_votes(s,world,true,left,jm,lm,f);marginal_votes(s,world,false,right,jm,rm,f);
    let x=exterior(s,world,true,f);let y=exterior(s,world,false,f);
    let lx=tally(left,f);let ry=tally(right,f);
    assert(jm*(rm*lx)==(lm*rm)*x) by(nonlinear_arith) requires jm*lx==lm*x;
    assert(jm*(lm*ry)==(lm*rm)*y) by(nonlinear_arith) requires jm*ry==rm*y;
    roster::continuation::scaled(rm*lx,lm*ry,jm);roster::continuation::scaled(x,y,lm*rm);
    let reference=|u:w::Rows|model::<P,_,_,_>(s,a,p,l,r,start,n,proj,u);
    let lost=dev::integrate(s,|u:w::Rows|z::risk(a,p,h::channels::<P>(dev::roster(s),u,true)+seq![],start,n,l,r));
    let cost=dev::integrate(s,|u:w::Rows|charge(world(u),reference(u),k));
    let price=dev::factor(s)*(support::mass(h::laws(dev::roster(s)))*prices::total(caps));
    let bound=d*cost+k*(d*lost+price);
    mul_bound(d*traffic::dist(x,y),bound,lm*rm);
    assert(d*jm*traffic::dist(rm*lx,lm*ry)==lm*rm*(d*traffic::dist(x,y))) by(nonlinear_arith)
        requires jm*traffic::dist(rm*lx,lm*ry)==(lm*rm)*traffic::dist(x,y);
}

}
