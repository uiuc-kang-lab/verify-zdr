use vstd::prelude::*;
use crate::signed_expression::reported;
verus! {
pub open spec fn insert(v:Seq<nat>, a:Seq<nat>)->Seq<nat> {
    v.update(3,a[0]).update(8,a[1]).update(9,a[2]).update(11,a[3]).update(15,a[4]).update(16,a[5]).update(17,a[6]).update(20,a[7]).update(27,a[8]).update(28,a[9]).update(29,a[10]).update(31,a[11]).update(32,a[12]).update(33,a[13])
}
pub proof fn positions(q:Seq<nat>,v:Seq<nat>,a:Seq<nat>)
    requires q.len()==10,v.len()==38,a.len()==14,
    ensures reported(q,insert(v,a))==reported(q,insert(v,Seq::new(14,|_:int|0nat)))+2*(a[0]+a[1]+a[2]+a[3]+a[4]+a[5]+a[6]+a[7]+a[8]+a[9]+a[10]+a[11]+a[12]+a[13]),
{
    let x=insert(v,a);let z=insert(v,Seq::new(14,|_:int|0nat));
    assert forall|i:int|0<=i<38 && i!=3 && i!=8 && i!=9 && i!=11 && i!=15 && i!=16 && i!=17 && i!=20 && i!=27 && i!=28 && i!=29 && i!=31 && i!=32 && i!=33 implies #[trigger] x[i]==z[i] by {}
    assert(x[3]==a[0] && z[3]==0);
    assert(x[8]==a[1] && z[8]==0);
    assert(x[9]==a[2] && z[9]==0);
    assert(x[11]==a[3] && z[11]==0);
    assert(x[15]==a[4] && z[15]==0);
    assert(x[16]==a[5] && z[16]==0);
    assert(x[17]==a[6] && z[17]==0);
    assert(x[20]==a[7] && z[20]==0);
    assert(x[27]==a[8] && z[27]==0);
    assert(x[28]==a[9] && z[28]==0);
    assert(x[29]==a[10] && z[29]==0);
    assert(x[31]==a[11] && z[31]==0);
    assert(x[32]==a[12] && z[32]==0);
    assert(x[33]==a[13] && z[33]==0);
    reveal(reported);
}
}

verus! {
use crate::reduction::{self as md,Compression,Input,Bytes};
pub type Choice=Option<(Input,Input)>;
pub type Driver=spec_fn(nat,nat)->Choice;
pub open spec fn submitted(choice:Choice)->bool {
    match choice {None=>true,Some((x,y))=>md::valid(x) && md::valid(y)}
}
pub open spec fn disagreement(c:Compression,iv:Bytes,choice:Choice)->bool {
    match choice {None=>false,Some((x,y))=>(md::hash(c,iv,x)==md::hash(c,iv,y))!=(x==y)}
}
pub open spec fn witnessed(c:Compression,iv:Bytes,choice:Choice)->bool {
    match choice {None=>false,Some((x,y))=>{
        let a=md::blocks(md::message(x));let b=md::blocks(md::message(y));
        disagreement(c,iv,choice) && exists|i:int,j:int|0<=i<a.len() && 0<=j<b.len() && md::merge(c,md::point(c,iv,a,i),md::point(c,iv,b,j))
             && md::point(c,iv,a,i).1.len()==64 && md::point(c,iv,b,j).1.len()==64
    }}
}
/// The same public-key value, random coins, choice and row weight occur in both counts.
pub struct Trial {
    pub compression:Compression,pub iv:Bytes,pub driver:Driver,pub key:spec_fn(nat)->nat,
    pub weight:spec_fn(nat)->nat,pub n:nat,
}
impl Trial {
    pub open spec fn choice(self,i:nat)->Choice {(self.driver)((self.key)(i),i)}
    pub open spec fn valid(self)->bool {forall|i:nat|i<self.n ==> submitted(self.choice(i))}
    pub open spec fn count(self,k:nat,checker:bool)->nat
        decreases k,
    {if k==0 {0} else {
        let i=(k-1) as nat;let z=self.choice(i);
        self.count(i,checker)+if if checker {witnessed(self.compression,self.iv,z)} else {disagreement(self.compression,self.iv,z)}
            {(self.weight)(i)} else {0nat}
    }}
    pub proof fn transfer(self,k:nat)
        requires self.valid(),k<=self.n,
        ensures self.count(k,false)==self.count(k,true),
        decreases k,
    {
        if k>0 {
            let i=(k-1) as nat;self.transfer(i);let z=self.choice(i);
            assert(submitted(z));
            if disagreement(self.compression,self.iv,z) {
                let (x,y)=z.unwrap();
                md::extract(self.compression,self.iv,x,y);
            }
        }
    }
}
pub proof fn applications(q:Seq<nat>,v:Seq<nat>,tests:Seq<Trial>)
    requires q.len()==10,v.len()==38,tests.len()==14,forall|i:int|0<=i<14 ==> #[trigger] tests[i].valid(),
    ensures reported(q,insert(v,tests.map(|_:int,t:Trial|t.count(t.n,false))))
        <=reported(q,insert(v,tests.map(|_:int,t:Trial|t.count(t.n,true)))),
{
    hide(reported);
    let a=tests.map(|_:int,t:Trial|t.count(t.n,false));let b=tests.map(|_:int,t:Trial|t.count(t.n,true));
    assert forall|i:int|0<=i<14 implies #[trigger] a[i]<=b[i] by {tests[i].transfer(tests[i].n);}
    positions(q,v,a);positions(q,v,b);
}
}
