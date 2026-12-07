use vstd::prelude::*;
use crate::{aliases, pool, quotient::{alphabet,offset}};

verus! {
pub enum Seed { Pending, Refused, Direct, Recovered }
pub open spec fn seed(h:Seq<pool::Event>,returned:bool)->Seed {
    let s=pool::ended(pool::start(),h);
    if !returned {Seed::Pending} else if s.bytes.len()<48 {Seed::Refused}
    else if s.lane==0 {Seed::Direct} else {Seed::Recovered}
}
pub proof fn selected_pool(h:Seq<pool::Event>,returned:bool)
    requires pool::legal(pool::start(),h),returned ==> !pool::ended(pool::start(),h).active,
    ensures pool::calls(h)<=156,
       (seed(h,returned)==Seed::Pending)==!returned,
       (seed(h,returned)==Seed::Refused)==(returned && pool::tape(h).len()<48),
       (seed(h,returned)==Seed::Direct || seed(h,returned)==Seed::Recovered)
           ==(returned && pool::tape(h).len()==48),
       (seed(h,returned)==Seed::Recovered)==(returned && pool::tape(h).len()==48 && pool::ended(pool::start(),h).lane!=0),
{pool::combined(h);}

// The pair is aligned at one named operation. A generation is a new fixed-base draw;
// sharing a previously generated key on subsequent connections is an ordinary Other event.
#[allow(inconsistent_fields)]
pub enum Pair {
    SeedPair{left:Seed,right:Seed},
    Generation{left:nat,right:nat},
    Other{left:nat,right:nat},
}
pub enum Cause { Pending, Refusal, Recovery, OtherSource, DifferentKey, RepeatedKey, OtherView }
pub type Project=spec_fn(Seed)->nat;
pub open spec fn identity(i:nat)->nat {
    if i<=offset() && 2*i>offset() {(offset()-i) as nat} else {i}
}
pub proof fn public_identity(i:nat,j:nat)
    requires i<alphabet(),j<alphabet(),
    ensures (identity(i)==identity(j))==crate::quotient::same_quotient(i,j),
{crate::quotient::classify(i,j);}
pub open spec fn observation(p:Pair,left_arm:bool,project:Project)->(nat,nat) {
    match p {
        Pair::SeedPair{left,right} => (0,project(if left_arm{left}else{right})),
        Pair::Generation{left,right}=>(1,identity(if left_arm{left}else{right})),
        Pair::Other{left,right}=>(2,if left_arm{left}else{right}),
    }
}
pub open spec fn step(p:Pair,prior:Seq<nat>,project:Project,exclude_repeat:bool)->Option<Cause> {
    match p {
        Pair::SeedPair{left,right} =>
            if project(left)==project(right){None}
            else if left==Seed::Pending || right==Seed::Pending{Some(Cause::Pending)}
            else if left==Seed::Recovered{Some(Cause::Recovery)}
            else if left==Seed::Refused{Some(Cause::Refusal)}
            else {Some(Cause::OtherSource)},
        Pair::Generation{left,right} =>
            if identity(left)!=identity(right){Some(Cause::DifferentKey)}
            else if exclude_repeat && aliases::repeated(prior,left){Some(Cause::RepeatedKey)}
            else {None},
        Pair::Other{left,right} => if left==right{None}else{Some(Cause::OtherView)},
    }
}
pub open spec fn prior(es:Seq<Pair>)->Seq<nat> decreases es.len(),
{
    if es.len()==0 {Seq::empty()} else {
        let p=prior(es.drop_last());
        match es.last() {Pair::Generation{left,..}=>p.push(left),_=>p}
    }
}
pub open spec fn view(es:Seq<Pair>,left_arm:bool,project:Project)->Seq<(nat,nat)> decreases es.len(),
{ if es.len()==0 {Seq::empty()} else {view(es.drop_last(),left_arm,project).push(observation(es.last(),left_arm,project))} }
pub open spec fn first(es:Seq<Pair>,project:Project,excluded:bool)->Option<Cause> decreases es.len(),
{
    if es.len()==0 {None} else {
        let p=es.drop_last();
        match first(p,project,excluded){Some(c)=>Some(c),None=>step(es.last(),prior(p),project,excluded)}
    }
}
pub proof fn common(es:Seq<Pair>,project:Project,excluded:bool)
    ensures first(es,project,excluded).is_none() ==> view(es,true,project)==view(es,false,project),
    decreases es.len(),
{if es.len()>0{common(es.drop_last(),project,excluded);}}
pub open spec fn admitted(es:Seq<Pair>)->bool decreases es.len(),
{es.len()==0 || (admitted(es.drop_last()) && match es.last() {
        Pair::Generation{left,right}=>left<alphabet() && right<alphabet(),_=>true})}
pub proof fn clean_frontier(es:Seq<Pair>,project:Project)
    requires admitted(es),first(es,project,true).is_none(),
    ensures aliases::clean(prior(es)),decreases es.len(),
{
    if es.len()>0{
        let prev=es.drop_last();clean_frontier(prev,project);
        match es.last(){Pair::Generation{left,..}=>{
            let p=prior(prev);assert(p.push(left).drop_last() =~= p);
        },_=>{}}
    }
}
pub proof fn first_joint_generation(es:Seq<Pair>,project:Project,i:nat,j:nat)
    requires admitted(es),first(es,project,true).is_none(),i<alphabet(),j<alphabet(),identity(i)==identity(j),
    ensures (first(es.push(Pair::Generation{left:i,right:j}),project,true)==Some(Cause::RepeatedKey))
                ==aliases::includes(aliases::blocked(prior(es)),i),
{
    clean_frontier(es,project);aliases::membership(prior(es),i);
    assert(es.push(Pair::Generation{left:i,right:j}).drop_last() =~= es);
}
pub struct Row { pub weight:nat,pub active:bool,pub events:Seq<Pair> }
pub open spec fn valid(rs:Seq<Row>,p:Project)->bool decreases rs.len(),
{
    rs.len()==0 || (valid(rs.drop_last(),p) && admitted(rs.last().events)
        && (!rs.last().active ==> view(rs.last().events,true,p)==view(rs.last().events,false,p)))
}
pub open spec fn votes(rs:Seq<Row>,left_arm:bool,p:Project,test:spec_fn(Seq<(nat,nat)>)->bool)->nat decreases rs.len(),
{
    if rs.len()==0{0}else{let r=rs.last();votes(rs.drop_last(),left_arm,p,test)
        +if test(view(r.events,left_arm,p)){r.weight}else{0}}
}
pub open spec fn fee(r:Row,p:Project,excluded:bool)->Option<Cause>
{if r.active {first(r.events,p,excluded)} else {None}}
pub open spec fn charged(rs:Seq<Row>,p:Project,excluded:bool,which:spec_fn(Cause)->bool)->nat decreases rs.len(),
{if rs.len()==0 {0} else {let r=rs.last();charged(rs.drop_last(),p,excluded,which)
    +match fee(r,p,excluded) {Some(c)=>if which(c){r.weight}else{0},None=>0}}}
pub proof fn distinguishing(rs:Seq<Row>,p:Project,excluded:bool,test:spec_fn(Seq<(nat,nat)>)->bool)
    requires valid(rs,p),
    ensures votes(rs,true,p,test)<=votes(rs,false,p,test)+charged(rs,p,excluded,|_:Cause|true),
        votes(rs,false,p,test)<=votes(rs,true,p,test)+charged(rs,p,excluded,|_:Cause|true),
    decreases rs.len(),
{
    if rs.len()>0{distinguishing(rs.drop_last(),p,excluded,test);common(rs.last().events,p,excluded);}
}
pub proof fn split(rs:Seq<Row>,p:Project,excluded:bool,a:spec_fn(Cause)->bool,b:spec_fn(Cause)->bool)
    requires forall|c:Cause| !(#[trigger] a(c) && #[trigger] b(c)),
    ensures charged(rs,p,excluded,|c:Cause|a(c)||b(c))==charged(rs,p,excluded,a)+charged(rs,p,excluded,b),
    decreases rs.len(),
{if rs.len()>0{split(rs.drop_last(),p,excluded,a,b);if let Some(c)=fee(rs.last(),p,excluded){assert(!(a(c)&&b(c)));}}}
}
