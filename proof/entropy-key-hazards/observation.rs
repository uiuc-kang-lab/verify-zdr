use vstd::prelude::*;
use crate::{accounting::{self as g,Pair,Row,Project,Cause},quotient::{alphabet,same_quotient}};

verus! {
// The class index is an internal proof coordinate. The actual observer receives key bytes.
pub enum Visible { Source(nat), Key(Seq<u8>), Other(nat) }
pub type PublicKey=spec_fn(nat)->Seq<u8>;
pub open spec fn returned_quotient(pk:PublicKey)->bool {
    forall|i:nat,j:nat| i<alphabet() && j<alphabet() ==>
        (#[trigger] pk(i)==#[trigger] pk(j))==same_quotient(i,j)
}
pub open spec fn disclosed(es:Seq<Pair>,left_arm:bool,p:Project,pk:PublicKey)->Seq<Visible>
    decreases es.len(),
{
    if es.len()==0{Seq::empty()}else{
        let e=es.last();let prev=disclosed(es.drop_last(),left_arm,p,pk);
        prev.push(match e{
            Pair::SeedPair{left,right}=>Visible::Source(p(if left_arm{left}else{right})),
            Pair::Generation{left,right}=>Visible::Key(pk(if left_arm{left}else{right})),
            Pair::Other{left,right}=>Visible::Other(if left_arm{left}else{right}),
        })
    }
}
pub open spec fn publish(s:Seq<(nat,nat)>,pk:PublicKey)->Seq<Visible> decreases s.len(),
{
    if s.len()==0{Seq::empty()}else{
        let (kind,data)=s.last();
        publish(s.drop_last(),pk).push(if kind==0{Visible::Source(data)}else if kind==1{Visible::Key(pk(data))}
            else{Visible::Other(data)})
    }
}
pub proof fn original_bytes(es:Seq<Pair>,left_arm:bool,p:Project,pk:PublicKey)
    requires returned_quotient(pk),g::admitted(es),
    ensures disclosed(es,left_arm,p,pk)==publish(g::view(es,left_arm,p),pk),
    decreases es.len(),
{
    if es.len()>0{
        let prev=es.drop_last();let e=es.last();original_bytes(prev,left_arm,p,pk);
        assert(g::view(es,left_arm,p).drop_last() =~= g::view(prev,left_arm,p));
        match e{Pair::Generation{left,right}=>{
            let x=if left_arm{left}else{right};let j=g::identity(x);
            g::public_identity(x,j);assert(pk(x)==pk(j));
        },_=>{}}
    }
}
pub open spec fn decisions(rs:Seq<Row>,left_arm:bool,p:Project,pk:PublicKey,
                           test:spec_fn(Seq<Visible>)->bool)->nat decreases rs.len(),
{
    if rs.len()==0{0}else{let r=rs.last();decisions(rs.drop_last(),left_arm,p,pk,test)
       +if test(disclosed(r.events,left_arm,p,pk)){r.weight}else{0}}
}
proof fn marginal(rs:Seq<Row>,l:bool,p:Project,pk:PublicKey,t:spec_fn(Seq<Visible>)->bool)
    requires g::valid(rs,p),returned_quotient(pk),
    ensures decisions(rs,l,p,pk,t)==g::votes(rs,l,p,|s:Seq<(nat,nat)>|t(publish(s,pk))),
    decreases rs.len(),
{if rs.len()>0{marginal(rs.drop_last(),l,p,pk,t);original_bytes(rs.last().events,l,p,pk);}}

pub proof fn public_bound(rs:Seq<Row>,p:Project,pk:PublicKey,excluded:bool,t:spec_fn(Seq<Visible>)->bool)
    requires g::valid(rs,p),returned_quotient(pk),
    ensures decisions(rs,true,p,pk,t)<=decisions(rs,false,p,pk,t)+g::charged(rs,p,excluded,|_:Cause|true),
            decisions(rs,false,p,pk,t)<=decisions(rs,true,p,pk,t)+g::charged(rs,p,excluded,|_:Cause|true),
{
    marginal(rs,true,p,pk,t);marginal(rs,false,p,pk,t);
    g::distinguishing(rs,p,excluded,|s:Seq<(nat,nat)>|t(publish(s,pk)));
}
}
