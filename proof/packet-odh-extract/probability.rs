use vstd::prelude::*;
use crate::{experiment::*,finite,reduction as kdf,signed_expression::reported};
use kdf::{Hmac,Game,Edge};
verus! {
pub struct Population {
    pub group:Group,pub exponent:spec_fn(nat)->nat,pub samples:nat,pub p:spec_fn(nat)->Policy,pub test:spec_fn(nat)->Observer,
    pub weight:spec_fn(nat)->nat,pub contexts:nat,pub mode:Mode,pub h:Hmac,pub t:nat,pub s:nat,
}
proof fn equal(n:nat,a:spec_fn(nat)->nat,b:spec_fn(nat)->nat)
    requires forall|i:nat|i<n ==> #[trigger] a(i)==b(i),
    ensures finite::sum(n,a)==finite::sum(n,b),decreases n,
{if n>0 {equal((n-1) as nat,a,b);assert(a((n-1) as nat)==b((n-1) as nat));}}
impl Population {
    pub open spec fn setup(self,u:nat)->Setup {
        let k=Secrets{a:(self.exponent)(u%self.samples),b:(self.exponent)(u/self.samples)};
        Setup{group:self.group,keys:k,mode:self.mode,t:self.t,s:self.s}
    }
    pub proof fn independent(self,i:nat,j:nat)
        requires i<self.samples,j<self.samples,
        ensures ({
            let u=j*self.samples+i;
            u<self.samples*self.samples && self.setup(u).keys==Secrets{a:(self.exponent)(i),b:(self.exponent)(j)}
        }),
    {
        vstd::arithmetic::div_mod::lemma_fundamental_div_mod_converse((j*self.samples+i) as int,self.samples as int,j as int,i as int);
        assert(j*self.samples+i<self.samples*self.samples) by(nonlinear_arith) requires i<self.samples,j<self.samples;
    }
    pub open spec fn represented(self)->bool {
        &&& self.samples>0
        &&& forall|u:nat|u<self.samples*self.samples ==> self.group.valid(#[trigger] self.setup(u).keys)
        &&& forall|x:Point,y:Point| #[trigger] (self.group.encode)(x)==#[trigger] (self.group.encode)(y) ==> x==y
        &&& forall|k:kdf::Bytes,m:kdf::Bytes|k.len()==32 ==> #[trigger] (self.h)(k,m).len()==32
    }
    pub open spec fn mark(self,i:nat,u:nat,g:Game,d:nat)->nat {
        let u=self.setup(u);let b=kdf::deck(self.t,d);
        if ((self.test)(i))(u.public().names,u.transcript(self.h,b,g,(self.p)(i))) {(self.weight)(i)} else {0}
    }
    pub open spec fn votes(self,g:Game)->nat {
        finite::sum(self.contexts,|i:nat|self.by_key(i,g))
    }
    pub open spec fn by_key(self,i:nat,g:Game)->nat {
        finite::sum(self.samples*self.samples,|u:nat|finite::sum(kdf::space(self.t),|d:nat|self.mark(i,u,g,d)))
    }
    pub proof fn lift(self,e:Edge)
        requires kdf::proper(e,self.t),
        ensures self.votes(kdf::ends(e,self.t).0)==self.votes(kdf::ends(e,self.t).1),
    {
        let (a,b)=kdf::ends(e,self.t);let size=kdf::space(self.t);
        let fa=|i:nat|self.by_key(i,a);let fb=|i:nat|self.by_key(i,b);
        assert forall|i:nat|i<self.contexts implies #[trigger] fa(i)==fb(i) by {
            let ra=|u:nat|finite::sum(size,|d:nat|self.mark(i,u,a,d));
            let rb=|u:nat|finite::sum(size,|d:nat|self.mark(i,u,b,d));
            assert forall|u:nat|u<self.samples*self.samples implies #[trigger] ra(u)==rb(u) by {
                assert forall|d:nat|d<size implies #[trigger] self.mark(i,u,a,d)==self.mark(i,u,b,d) by {
                    finite::rank_roundtrip(d,kdf::bytes_needed(self.t));self.setup(u).coupling(self.h,kdf::deck(self.t,d),(self.p)(i),e);
                }
                equal(size,|d:nat|self.mark(i,u,a,d),|d:nat|self.mark(i,u,b,d));
            }
            equal(self.samples*self.samples,ra,rb);
        }
        equal(self.contexts,fa,fb);
    }
    pub proof fn chain(self,j:nat)
        requires j<=self.t,
        ensures kdf::gap(self.votes(Game::Hybrid(0)),self.votes(Game::Hybrid(j)))<=kdf::expansions(|g:Game|self.votes(g),j),
        decreases j,
    {
        hide(Population::votes);
        if j>0 {let k=(j-1) as nat;self.chain(k);self.lift(Edge::ExpandStart(k));self.lift(Edge::ExpandEnd(k));}
    }
    pub open spec fn outer(self)->nat {kdf::gap(self.votes(Game::Real),self.votes(Game::Ideal))}
    pub open spec fn residual(self)->nat {kdf::gap(self.votes(Game::ExtractReal),self.votes(Game::ExtractRF))}
    pub open spec fn reduced(self)->nat {self.residual()+kdf::expansions(|g:Game|self.votes(g),self.t)}
    pub proof fn complete(self) ensures self.outer()<=self.reduced(), {
        hide(Population::votes);self.lift(Edge::Outer);self.lift(Edge::ExtractEnd);self.lift(Edge::IdealEnd);self.chain(self.t);
    }
}
pub proof fn selected(q:Seq<nat>,v:Seq<nat>,p:Population)
    requires q.len()==10,v.len()==38,p.t==q[9]+2,p.s==q[9]+1,p.mode==Mode::Primitive,p.represented(),
    ensures reported(q,v.update(18,p.outer()))<=reported(q,v.update(18,p.reduced())),
        reported(q,v.update(18,p.reduced()))==reported(q,v.update(18,0))+(2*q[4]*q[7])*p.reduced(),
{
    hide(Population::votes);p.complete();
    let z=v.update(18,0);let a=v.update(18,p.outer());let b=v.update(18,p.reduced());
    assert forall|i:int|0<=i<38 && i!=18 implies z[i]==#[trigger] a[i] && z[i]==b[i] by {}
    assert((2*q[4]*q[7])*p.outer()<=(2*q[4]*q[7])*p.reduced()) by(nonlinear_arith) requires p.outer()<=p.reduced();
}
}

verus! {
/// A concrete inhabited byte domain exercises the representation constraints only.
pub proof fn inhabited(pt:Point,p:spec_fn(nat)->Policy,test:spec_fn(nat)->Observer)
    ensures exists|v:Population|v.represented() && v.t==5 && v.s==4 && v.contexts==1 && v.mode==Mode::Primitive,
{
    let grp=Group{public:|_:nat|pt,dh:|_:nat,y:Point|y,
        encode:|y:Point|y@,equivalent:|x:Point,y:Point|x==y};
    let v=Population{group:grp,exponent:|i:nat|i,samples:2,p,test,weight:|_:nat|1nat,
        contexts:1,mode:Mode::Primitive,h:|_:kdf::Bytes,_:kdf::Bytes|pt@,t:5,s:4};
    assert forall|x:Point,y:Point| #[trigger] (grp.encode)(x)==#[trigger] (grp.encode)(y) implies x==y by {
        assert(x =~= y);
    }
    assert(v.represented());
}
}
