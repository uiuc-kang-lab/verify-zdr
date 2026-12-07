use vstd::prelude::*;
use crate::{blocks::Table, signed_expression::reported, traffic::*};
verus! {
#[verifier::reject_recursive_types(T)]
pub struct Instance<T> {
    pub caller:Local<T>, pub keys:Local<Table>, pub ask:Ask<T>, pub test:Test<T>, pub horizon:nat,
}
impl<T> Instance<T> {
    pub open spec fn admitted(self)->bool {within(self.caller,self.ask,self.horizon)}
    pub open spec fn actual(self,z:bool)->nat {crate::traffic::real(self.caller,self.keys,self.ask,self.test,self.horizon,z)}
    pub open spec fn reference(self,z:bool)->nat {ideal(self.caller,self.keys,self.ask,self.test,self.horizon,z)}
    pub open spec fn privacy(self)->nat {dist(self.actual(false),self.actual(true))}
    pub open spec fn hop(self,z:bool)->nat {dist(self.actual(z),self.reference(z))}
    pub proof fn two(self) requires self.admitted(), ensures self.privacy()<=self.hop(false)+self.hop(true) {
        application(self.caller,self.keys,self.ask,self.test,self.horizon);
    }
}
pub open spec fn insert(v:Seq<nat>,left:nat,right:nat)->Seq<nat> {
    v.update(34,left).update(35,right)
}
proof fn difference(q:Seq<nat>,v:Seq<nat>,l:nat,r:nat)
    requires q.len()==10,v.len()==38,
    ensures reported(q,insert(v,l,r))==reported(q,insert(v,0,0))+(2*q[5])*l+(2*q[5])*r,
{
    let priced=insert(v,l,r);let baseline=insert(v,0,0);
    assert forall|j:int| 0<=j<38 && j!=34 && j!=35 implies #[trigger] priced[j]==baseline[j] by {}
    assert(priced[34]==l && priced[35]==r && baseline[34]==0 && baseline[35]==0);
    reveal(reported);
}
// All four denominators within each local experiment agree. Positive local
// scale factors can put its integer numerators in the signed common unit.
pub proof fn selected<T,U>(q:Seq<nat>,v:Seq<nat>,request:Instance<T>,response:Instance<U>,k:nat,j:nat)
    requires q.len()==10,v.len()==38,request.admitted(),response.admitted(),
    ensures reported(q,insert(v,k*request.privacy(),j*response.privacy()))<=
            reported(q,insert(v,k*(request.hop(false)+request.hop(true)),j*(response.hop(false)+response.hop(true)))),
            reported(q,insert(v,k*(request.hop(false)+request.hop(true)),j*(response.hop(false)+response.hop(true))))==
            reported(q,insert(v,0,0))+
                (2*q[5])*k*(request.hop(false)+request.hop(true))+
                (2*q[5])*j*(response.hop(false)+response.hop(true)),
{
    hide(reported);hide(crate::traffic::real);hide(ideal);hide(dist);hide(sum);hide(population);
    request.two();response.two();
    let a=request.privacy();let b=response.privacy();let c=request.hop(false)+request.hop(true);
    let d=response.hop(false)+response.hop(true);
    difference(q,v,k*a,j*b);difference(q,v,k*c,j*d);
    let w=2*q[5];
    assert(w*(k*a)+w*(j*b)<=w*(k*c)+w*(j*d)) by(nonlinear_arith) requires a<=c,b<=d;
    assert(w*(k*c)+w*(j*d)==w*k*c+w*j*d) by(nonlinear_arith);
}
}
