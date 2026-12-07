use vstd::prelude::*;
use crate::accounting::{self as game, Cause, Pair, Project, Row};
use crate::aliases::{self, Atom};

verus! {
// Keep the history at the draw. Earlier seed routes or observer decisions can
// change the conditional distribution even when the next API request is identical.
pub struct Candidate {pub history:Seq<Pair>,pub index:nat,pub weight:nat}
pub open spec fn candidates(es:Seq<Pair>,w:nat,p:Project)->Seq<Candidate> decreases es.len(),
{
    if es.len()==0 {Seq::empty()} else {
        let h=es.drop_last();let cs=candidates(h,w,p);
        match es.last(){
            Pair::Generation{left,right}=>if game::first(h,p,true).is_none()
                && game::identity(left)==game::identity(right){
                    cs.push(Candidate{history:h,index:left,weight:w})
                }else{cs},
            _=>cs,
        }
    }
}
pub open spec fn hit(c:Candidate)->bool
{aliases::includes(aliases::blocked(game::prior(c.history)),c.index)}
pub open spec fn mass(cs:Seq<Candidate>)->nat decreases cs.len(),
{if cs.len()==0 {0} else {mass(cs.drop_last())+if hit(cs.last()){cs.last().weight}else{0}}}
pub proof fn scan(es:Seq<Pair>,w:nat,p:Project)
    requires game::admitted(es),
    ensures mass(candidates(es,w,p))==if game::first(es,p,true)==Some(Cause::RepeatedKey){w}else{0},
    decreases es.len(),
{
    if es.len()>0{
        let prev=es.drop_last();let cs=candidates(prev,w,p);scan(prev,w,p);
        match es.last(){Pair::Generation{left,right}=>{
            if game::first(prev,p,true).is_none() && game::identity(left)==game::identity(right){
                let c=Candidate{history:prev,index:left,weight:w};
                assert(cs.push(c).drop_last() =~= cs);
                game::clean_frontier(prev,p);aliases::membership(game::prior(prev),left);
            }
        },_=>{}}
    }
}
pub open spec fn frontier(rs:Seq<Row>,p:Project)->Seq<Candidate> decreases rs.len(),
{
    if rs.len()==0 {Seq::empty()} else {
        let r=rs.last();let cs=frontier(rs.drop_last(),p);
        if r.active {cs+candidates(r.events,r.weight,p)}else{cs}
    }
}
proof fn add_mass(a:Seq<Candidate>,b:Seq<Candidate>)
    ensures mass(a+b)==mass(a)+mass(b),decreases b.len(),
{
    if b.len()>0 {
        assert((a+b).drop_last() =~= a+b.drop_last());add_mass(a,b.drop_last());
    }else{assert(a+b =~= a);}
}
pub proof fn actual(rs:Seq<Row>,p:Project)
    requires game::valid(rs,p),
    ensures mass(frontier(rs,p))==game::charged(rs,p,true,|c:Cause|c==Cause::RepeatedKey),
    decreases rs.len(),
{
    if rs.len()>0{
        let r=rs.last();let prev=rs.drop_last();actual(prev,p);
        if r.active {scan(r.events,r.weight,p);add_mass(frontier(prev,p),candidates(r.events,r.weight,p));}
    }
}

pub open spec fn bucket(cs:Seq<Candidate>,h:Seq<Pair>)->Seq<Atom> decreases cs.len(),
{if cs.len()==0 {Seq::empty()} else {
    let c=cs.last();let a=bucket(cs.drop_last(),h);
    if c.history==h {a.push(Atom{index:c.index,weight:c.weight})} else {a}
}}
pub open spec fn local_mass(cs:Seq<Candidate>,h:Seq<Pair>)->nat decreases cs.len(),
{if cs.len()==0 {0} else {let c=cs.last();local_mass(cs.drop_last(),h)
    +if c.history==h && hit(c) {c.weight}else{0}}}
pub proof fn one_bucket(cs:Seq<Candidate>,h:Seq<Pair>)
    ensures local_mass(cs,h)==aliases::hits(bucket(cs,h),aliases::blocked(game::prior(h))),
    decreases cs.len(),
{
    if cs.len()>0{
        let c=cs.last();let prev=cs.drop_last();one_bucket(prev,h);
        if c.history==h{
            let a=bucket(prev,h);let x=Atom{index:c.index,weight:c.weight};
            assert(a.push(x).drop_last() =~= a);
        }
    }
}
pub proof fn conditional_frontier(cs:Seq<Candidate>,h:Seq<Pair>,p:Project)
    requires game::admitted(h),game::first(h,p,true).is_none(),
    ensures ({
        let a=bucket(cs,h); let previous=game::prior(h);
        crate::quotient::alphabet()*local_mass(cs,h)<=aliases::weight(a)*(previous.len()+aliases::reflected(previous))
            +aliases::excess(a,aliases::blocked(previous))
    }),
{
    game::clean_frontier(h,p);one_bucket(cs,h);aliases::conditional_price(bucket(cs,h),game::prior(h));
}
}
