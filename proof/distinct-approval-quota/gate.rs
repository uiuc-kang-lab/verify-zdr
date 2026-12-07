// A candidate restricted issuer with a shared lifetime budget. The inner
// issuer performs every successful authorization and issues every document.
use alloc::vec::Vec;
use core::marker::PhantomData;
use vstd::prelude::*;
use crate::{finite_oracle as dist,setup,composition::Transport,nitro_client::{Authority,Initiator},issuer::{pe,Claim,Issuer,IssueEvent,Operation}, observer::keys,quota::{self,document,Path,Attempt}};

verus! {

pub struct Permit<I:Issuer>{ inner:I::Permit, claim:Claim, marker:PhantomData<I> }
impl<I:Issuer> Permit<I>{
    #[verifier::type_invariant]
    spec fn agrees(self)->bool{I::statement(&self.inner)==self.claim}
}

pub struct Limited<I:Issuer>{
    inner:I, target:Option<usize>, initial:usize, left:usize, log:Ghost<Seq<IssueEvent>>,
}
impl<I:Issuer> Limited<I>{
    pub closed spec fn slot(&self)->Option<usize>{self.target}
    pub closed spec fn capacity(&self)->usize{self.initial}
    #[verifier::type_invariant]
    spec fn within(self)->bool{
        keys(self.log@,|e:IssueEvent|document(e,self.target)).len()+self.left<=self.initial
    }

    pub fn new(inner:I,slot:Option<usize>,q:usize)->(out:Self)
        ensures out.slot()==slot, out.capacity()==q, out.activity().len()==0,
    {Self{inner,target:slot,initial:q,left:q,log:Ghost(Seq::empty())}}

    // Executable snapshot returns only the original public quota. The proof
    // carries the private log and its bound; neither is a public observation.
    pub fn audit(&self)->(out:usize)
        ensures out==self.capacity(),
            keys(self.activity(),|e:IssueEvent|document(e,self.slot())).len()<=out,
    {proof{use_type_invariant(&*self);} self.initial}
}

impl<I:Issuer> Issuer for Limited<I>{
    type Permit=Permit<I>;
    closed spec fn activity(&self)->Seq<IssueEvent>{self.log@}
    open spec fn digest(input:Seq<u8>)->[u8;32]{I::digest(input)}
    open spec fn authorized(c:Claim)->bool{I::authorized(c)}
    open spec fn issued(c:Claim,d:Seq<u8>)->bool{I::issued(c,d)}
    closed spec fn statement(p:&Self::Permit)->Claim{I::statement(&p.inner)}
    fn hash(bytes:&[u8])->(out:[u8;32]){I::hash(bytes)}
    fn authorize(&mut self,c:&Claim)->(out:Option<Self::Permit>){
        proof {use_type_invariant(&*self);}
        let result=self.inner.authorize(c);
        let ghost event=IssueEvent{claim:*c,operation:Operation::Authorize(result.is_some())};
        let ghost next=self.log@.push(event);
        proof {assert(next.drop_last() =~= self.log@);}
        self.log=Ghost(next);
        match result{Some(inner)=>Some(Permit{inner,claim:*c,marker:PhantomData}),None=>None}
    }
    fn issue(&mut self,p:Self::Permit)->(out:Option<Vec<u8>>){
        proof{use_type_invariant(&*self);use_type_invariant(&p);}
        let charged=match self.target {Some(s)=>s==p.claim.context,None=>true};
        let result=if charged && self.left==0 {None} else {
            if charged {self.left-=1;}
            self.inner.issue(p.inner)
        };
        let ghost event=IssueEvent{claim:p.claim,operation:Operation::Document(pe::bytes(result))};
        let ghost next=self.log@.push(event);
        proof {
            assert(next.drop_last() =~= self.log@);
            let prev=keys(self.log@,|e:IssueEvent|document(e,self.target));
            if document(event,self.target) is Some{
                let n=document(event,self.target).unwrap();
                vstd::set::lemma_set_insert_len(prev,n);
            }
            assert(keys(next,|e:IssueEvent|document(e,self.target)).len()+self.left<=self.initial);
        }
        self.log=Ghost(next);
        result
    }
}
// Dropping a prefix cannot add a previously absent eligible challenge.
proof fn after_cut(xs:Seq<IssueEvent>,i:int,slot:Option<usize>)
    requires 0<=i<=xs.len(),
    ensures keys(xs.skip(i),|e:IssueEvent|document(e,slot)).subset_of(keys(xs,|e:IssueEvent|document(e,slot))),
    decreases xs.len()-i,
{
    if i<xs.len() {
        after_cut(xs.drop_last(),i,slot);
        assert(xs.skip(i).drop_last() =~= xs.drop_last().skip(i));
        assert(xs.skip(i).last()==xs.last());
    }
}

pub fn certify<I:Issuer,A:Authority,N:Initiator,T:Transport>(g:&Limited<I>,
    Ghost(attempts):Ghost<Seq<Attempt<T>>>, Ghost(anchor):Ghost<Seq<IssueEvent>>, s:usize)
    ->(out:Ghost<Path<T>>)
    ensures out@.attempts==attempts, out@.anchor==anchor, out@.tip==g.activity(),
        ({
            let p=out@;let slot=g.slot();let q=g.capacity() as nat;
            let spare=keys(attempts,|a:Attempt<T>|quota::residual::<Limited<I>,A,N,T>(a,anchor,p.tip,slot));
            &&& keys(quota::window(anchor,p.tip),|e:IssueEvent|document(e,slot)).len()<=q
            &&& quota::hit(quota::words(attempts),q+(s as nat))<=if spare.len()>s {1nat} else {0nat}
        }),
{
    let q=g.audit();
    let ghost p=Path{attempts,anchor,tip:g.activity()};
    proof{
        let f=|e:IssueEvent|document(e,g.slot());
        if crate::coverage::prefix(anchor,p.tip){
            after_cut(p.tip,anchor.len() as int,g.slot());
            vstd::set_lib::lemma_len_subset(keys(quota::window(anchor,p.tip),f),keys(p.tip,f));
        }
        quota::run_bound::<Limited<I>,A,N,T>(p,g.slot(),q as nat,s as nat);
    }
    Ghost(p)
}

pub open spec fn excess_residual<I:Issuer,A:Authority,N:Initiator,T:Transport>(
    p:Path<T>,slot:Option<usize>,s:nat)->nat {
    let unaccounted=keys(p.attempts,|a:Attempt<T>|quota::residual::<Limited<I>,A,N,T>(a,p.anchor,p.tip,slot));
    if unaccounted.len()>s {1} else {0}
}

pub open spec fn capped<T:Transport>(p:Path<T>,slot:Option<usize>,q:nat)->bool {
    keys(quota::window(p.anchor,p.tip),|e:IssueEvent|document(e,slot)).len()<=q
}

proof fn eliminate_document_spill<I:Issuer,A:Authority,N:Initiator,T:Transport>(ps:dist::Law<Path<T>>,
    slot:Option<usize>,q:nat,s:nat)
    requires forall|i:int| 0<=i<ps.len() && (#[trigger]ps[i]).1>0 ==> capped(ps[i].0,slot,q),
    ensures dist::expectation(ps,|p:Path<T>|quota::spill::<Limited<I>,A,N,T>(p,slot,q,s))
        ==dist::expectation(ps,|p:Path<T>|excess_residual::<I,A,N,T>(p,slot,s)),
    decreases ps.len(),
{
    if ps.len()>0 {
        let prev=ps.drop_last();let (p,w)=ps.last();
        assert forall|i:int|0<=i<prev.len() && (#[trigger]prev[i]).1>0 implies capped(prev[i].0,slot,q) by {
            assert(prev[i]==ps[i]);
        }
        eliminate_document_spill::<I,A,N,T>(prev,slot,q,s);
        let f=|p:Path<T>|quota::spill::<Limited<I>,A,N,T>(p,slot,q,s);
        let g=|p:Path<T>|excess_residual::<I,A,N,T>(p,slot,s);
        if w>0 {assert(capped(p,slot,q)); assert(f(p)==g(p));}
        assert(w*f(p)==w*g(p)) by(nonlinear_arith) requires w==0 || f(p)==g(p);
        assert(dist::expectation(prev,f)==dist::expectation(prev,g));
        assert(dist::expectation(ps,f)==dist::expectation(prev,f)+w*f(p));
        assert(dist::expectation(ps,g)==dist::expectation(prev,g)+w*g(p));
    }
}

// certify supplies the sole resource condition on each represented positive
// ideal trajectory. The two outer trajectory weights have separate units.
pub proof fn capped_gap<I:Issuer,A:Authority,N:Initiator,T:Transport>(
    source:dist::Law<Seq<setup::Trial>>, ideal:dist::Law<Path<T>>, slot:Option<usize>,q:nat,s:nat)
    requires dist::weight(source)>0,dist::weight(ideal)>0, q+s<=usize::MAX,
        forall|j:int| 0<=j<ideal.len() && (#[trigger]ideal[j]).1>0 ==> capped(ideal[j].0,slot,q),
    ensures ({
        let r=dist::weight(source);let i=dist::weight(ideal);
        let a=dist::expectation(source,|ts:Seq<setup::Trial>|quota::hit(ts,q+s));
        let b=dist::expectation(ideal,|p:Path<T>|quota::hit(quota::words(p.attempts),q+s));
        let c=dist::expectation(ideal,|p:Path<T>|excess_residual::<I,A,N,T>(p,slot,s));
        &&& b<=c
        &&& quota::excess(a*i,c*r)<=if a*i>=b*r {(a*i-b*r) as nat} else {(b*r-a*i) as nat}
        &&& c==0 ==> b==0
    }),
{
    quota::public_threshold_gap::<Limited<I>,A,N,T>(source,ideal,slot,q,s);
    eliminate_document_spill::<I,A,N,T>(ideal,slot,q,s);
}
}
