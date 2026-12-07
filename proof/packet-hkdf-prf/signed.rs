use vstd::prelude::*;
use crate::{reduction::*, signed_expression::reported};
verus! {
pub struct Trial {pub mac:Hmac,pub choose:Choose,pub test:Test,pub callers:nat,pub quota:nat,pub scale:nat}
impl Trial {
    pub open spec fn votes(self,g:Game)->nat {crate::reduction::votes(self.quota,self.mac,self.choose,self.test,self.callers,g)}
    pub open spec fn real_risk(self)->nat {self.scale*gap(self.votes(Game::Real),self.votes(Game::Ideal))}
    pub open spec fn bound(self)->nat {
        self.scale*(gap(self.votes(Game::ExtractReal),self.votes(Game::ExtractRF))+expansions(|g:Game|self.votes(g),self.quota))
    }
    pub proof fn covers(self) ensures self.real_risk()<=self.bound() {
        complete(self.quota,self.mac,self.choose,self.test,self.callers);
        assert((|g:Game|self.votes(g)) =~= (|g:Game|crate::reduction::votes(self.quota,self.mac,self.choose,self.test,self.callers,g)));
        let actual=gap(self.votes(Game::Real),self.votes(Game::Ideal));
        let sum=gap(self.votes(Game::ExtractReal),self.votes(Game::ExtractRF))+expansions(|g:Game|self.votes(g),self.quota);
        assert(self.scale*actual<=self.scale*sum) by(nonlinear_arith) requires actual<=sum;
    }
}
pub open spec fn insert(v:Seq<nat>,a:Seq<nat>)->Seq<nat> {
    v.update(1,a[0]).update(2,a[1]).update(4,a[2]).update(5,a[3]).update(6,a[4]).update(10,a[5]).update(13,a[6])
}
proof fn component(q:Seq<nat>,v:Seq<nat>,a:Seq<nat>)
    requires q.len()==10,v.len()==38,a.len()==7,
    ensures reported(q,insert(v,a))==reported(q,insert(v,Seq::new(7,|_:int|0nat)))+
        (2*q[6])*(a[0]+a[1])+(2*q[5])*(a[2]+a[3]+a[4]+a[6])+(2*q[4])*a[5],
{
    let x=insert(v,a);let z=insert(v,Seq::new(7,|_:int|0nat));
    assert forall|i:int|0<=i<38 && i!=1 && i!=2 && i!=4 && i!=5 && i!=6 && i!=10 && i!=13
        implies #[trigger] x[i]==z[i] by {}
    assert(x[1]==a[0] && z[1]==0);
    assert(x[2]==a[1] && z[2]==0);
    assert(x[4]==a[2] && z[4]==0);
    assert(x[5]==a[3] && z[5]==0);
    assert(x[6]==a[4] && z[6]==0);
    assert(x[10]==a[5] && z[10]==0);
    assert(x[13]==a[6] && z[13]==0);
    let b=2*q[6];let c=2*q[5];
    assert(b*(a[0]+a[1])==b*a[0]+b*a[1]) by(nonlinear_arith);
    assert(c*(a[2]+a[3]+a[4]+a[6])==c*a[2]+c*a[3]+c*a[4]+c*a[6]) by(nonlinear_arith);
    reveal(reported);
}
pub proof fn selected(q:Seq<nat>,v:Seq<nat>,cases:Seq<Trial>)
    requires q.len()==10,v.len()==38,cases.len()==7,
    ensures reported(q,insert(v,cases.map(|_:int,x:Trial|x.real_risk())))<=
            reported(q,insert(v,cases.map(|_:int,x:Trial|x.bound()))),
{
    hide(reported);hide(Trial::real_risk);hide(Trial::bound);
    let l=cases.map(|_:int,x:Trial|x.real_risk());let r=cases.map(|_:int,x:Trial|x.bound());
    assert forall|i:int|0<=i<7 implies #[trigger] l[i]<=r[i] by {cases[i].covers();}
    component(q,v,l);component(q,v,r);
    let b=2*q[6];let c=2*q[5];let d=2*q[4];
    assert(b*(l[0]+l[1])<=b*(r[0]+r[1])) by(nonlinear_arith) requires l[0]<=r[0],l[1]<=r[1];
    assert(c*(l[2]+l[3]+l[4]+l[6])<=c*(r[2]+r[3]+r[4]+r[6])) by(nonlinear_arith)
        requires l[2]<=r[2],l[3]<=r[3],l[4]<=r[4],l[6]<=r[6];
    assert(d*l[5]<=d*r[5]) by(nonlinear_arith) requires l[5]<=r[5];
}
}
