// The public router owns an inventory. Only its trusted setup can directly mount
// an endpoint; purely public code may ask an installed ambient factory by any name.
use alloc::vec::Vec;
use vstd::prelude::*;
use crate::{bridge::{Local,Seed},composition::Handler,effects::Io,issuer::Issuer,
            nitro_client::{Authority,Initiator},noise_nk::Primitives,transparent_driver::{self as service,End,Policy}};

verus! {
pub trait Endpoint {
    spec fn owner(&self)->usize;
    spec fn qualified(&self)->bool;
    fn where_at(&self)->(id:usize) ensures id==self.owner();
}
pub type Cap<P,J,A,N,I,H> = Local<Seed<P,J,A,N>,I,H>;
impl<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler> Endpoint for Cap<P,J,A,N,I,H> {
    open spec fn owner(&self)->usize {self.owner()}
    open spec fn qualified(&self)->bool {
        self.state().provider().pending.is_none() && self.state().provider().returned@.is_none() && self.handler().ready()
    }
    fn where_at(&self)->(id:usize){self.locator()}
}
pub trait Factory<T:Endpoint> {
    fn serve(&mut self,owner:usize)->(p:Option<T>)
        ensures p matches Some(c) ==> c.qualified();
}

pub enum Origin {Admission,Factory(usize,nat)}
pub struct Cell<T>{owner:usize,value:Option<T>,origin:Ghost<Origin>}
pub struct Use {pub slot:usize,pub owner:usize,pub origin:Origin,pub end:End}
pub struct Setup<T:Endpoint,F:Factory<T>>{
    slots:Vec<Cell<T>>,factory:Option<(usize,F)>,history:Ghost<Seq<Use>>,requests:Ghost<nat>,direct:Ghost<nat>,
}
pub struct Port<T:Endpoint,F:Factory<T>>{book:Setup<T,F>}
impl<T:Endpoint,F:Factory<T>> Setup<T,F>{
    pub closed spec fn size(&self)->nat {self.slots@.len()}
    pub closed spec fn dir(&self,i:int)->(usize,Origin,bool) {
        (self.slots@[i].owner,self.slots@[i].origin@,self.slots@[i].value.is_some())
    }
    pub closed spec fn grants(&self)->Option<usize> {match self.factory {Some((id,_))=>Some(id),None=>None}}
    pub closed spec fn admissions(&self)->nat {self.direct@}
    pub closed spec fn calls(&self)->nat {self.requests@}
    pub closed spec fn log(&self)->Seq<Use>{self.history@}
    pub closed spec fn valid(&self)->bool{
        &&& self.size()<=self.admissions()+self.calls()
        &&& forall|i:int| 0<=i<self.size() ==> {
            let c=#[trigger] self.slots@[i];
            &&& (c.value matches Some(t) ==> t.qualified() && t.owner()==c.owner)
            &&& (c.origin@ matches Origin::Factory(id,k) ==> self.grants()==Some(id) && k<self.calls())
        }
        &&& forall|i:int,j:int| 0<=i<j<self.size() ==> {
            let a=#[trigger] self.slots@[i];let b=#[trigger] self.slots@[j];
            a.origin@ is Factory && b.origin@ is Factory ==> a.origin@!=b.origin@
        }
        &&& forall|i:int| 0<=i<self.log().len() ==> {
            let u=#[trigger] self.log()[i];
            u.slot<self.size() && self.dir(u.slot as int)==(u.owner,u.origin,false)
        }
        &&& forall|i:int,j:int| 0<=i<j<self.log().len() ==> (#[trigger] self.log()[i]).slot!=(#[trigger] self.log()[j]).slot
    }
    pub fn new(factory:Option<(usize,F)>)->(s:Self)
        ensures s.valid(),s.admissions()==0,s.size()==0,s.log().len()==0,s.calls()==0,
            s.grants()==match factory{None=>None,Some((id,_))=>Some(id)},
    {Self{slots:Vec::new(),factory,history:Ghost(Seq::empty()),requests:Ghost(0),direct:Ghost(0)}}

    pub fn router(self)->(p:Port<T,F>)
        ensures p.state()==self,
    {Port{book:self}}

    fn insert(&mut self,t:T,Ghost(kind):Ghost<Origin>)->(slot:Option<usize>)
        requires old(self).valid(),t.qualified(),
            kind matches Origin::Factory(id,n) ==> old(self).grants()==Some(id) && n<old(self).calls() && old(self).size()<old(self).calls()+old(self).admissions()
                && forall|i:int| 0<=i<old(self).size() ==> (#[trigger] old(self).dir(i)).1!=kind,
        ensures final(self).valid(),final(self).grants()==old(self).grants(),
            final(self).calls()==old(self).calls(),final(self).log()==old(self).log(),
            forall|i:int| 0<=i<old(self).size() ==> #[trigger] final(self).dir(i)==old(self).dir(i),
            final(self).admissions()==old(self).admissions()+if slot.is_some() && kind is Admission {1nat}else{0nat},
            match slot{Some(i)=>i==old(self).size() && final(self).size()==i+1 && final(self).dir(i as int)==(t.owner(),kind,true),
                       None=>old(self).size()==usize::MAX && *final(self)==*old(self)},
    {
        let i=self.slots.len();if i==usize::MAX {return None;}
        let owner=t.where_at();
        proof {if kind is Admission {self.direct=Ghost(self.direct@+1);}}
        self.slots.push(Cell{owner,value:Some(t),origin:Ghost(kind)});
        proof {
            assert forall|a:int,b:int| 0<=a<b<self.size() implies {
                let x=#[trigger] self.slots@[a];let y=#[trigger] self.slots@[b];
                x.origin@ is Factory && y.origin@ is Factory ==> x.origin@!=y.origin@
            } by {if b==i{assert(old(self).dir(a).1==self.slots@[a].origin@);}}
        }
        Some(i)
    }

    // Requires the actual owned endpoint, even when its address and bytes are public.
    pub fn admit(&mut self,t:T)->(r:Option<usize>)
        requires old(self).valid(),t.qualified(),
        ensures final(self).valid(),final(self).grants()==old(self).grants(),
            final(self).calls()==old(self).calls(),final(self).log()==old(self).log(),
            forall|k:int| 0<=k<old(self).size() ==> #[trigger] final(self).dir(k)==old(self).dir(k),
            final(self).admissions()==old(self).admissions()+if r.is_some(){1nat}else{0nat},
            match r{Some(i)=>i==old(self).size() && final(self).size()==i+1 && final(self).dir(i as int)==(t.owner(),Origin::Admission,true),
                       None=>*final(self)==*old(self)},
    {self.insert(t,Ghost(Origin::Admission))}
}

impl<T:Endpoint,F:Factory<T>> Port<T,F>{
    pub closed spec fn state(&self)->Setup<T,F>{self.book}
    // Reentry from trusted provisioning still requires the materialized T.
    // The byte-only controller below has no T argument or return slot.
    pub fn admit_external(&mut self,t:T)->(r:Option<usize>)
        requires old(self).state().valid(),t.qualified(),
        ensures ({let a=old(self).state();let b=final(self).state();
            &&& b.valid() && b.calls()==a.calls() && b.grants()==a.grants() && b.log()==a.log()
            &&& forall|k:int| 0<=k<a.size() ==> #[trigger] b.dir(k)==a.dir(k)
            &&& b.admissions()==a.admissions()+if r.is_some(){1nat}else{0nat}
            &&& match r {Some(i)=>i==a.size() && b.size()==i+1 && b.dir(i as int)==(t.owner(),Origin::Admission,true),None=>b==a}
        }),
    {self.book.admit(t)}
    // No secrecy of the factory address is used. Failed and wrong-owner returns
    // may consume a factory call; only a newly supplied same-owner cap can add a seat.
    pub fn request(&mut self,address:usize,owner:usize)->(r:Option<usize>)
        requires old(self).state().valid(),
        ensures ({let a=old(self).state();let b=final(self).state();
            &&& b.valid() && b.grants()==a.grants() && b.log()==a.log()
            &&& b.admissions()==a.admissions()
            &&& b.calls()==a.calls()+if a.grants()==Some(address){1nat}else{0nat}
            &&& forall|i:int| 0<=i<a.size() ==> #[trigger] b.dir(i)==a.dir(i)
            &&& match r {Some(i)=>a.grants()==Some(address) && i==a.size() && b.size()==i+1 &&
                b.dir(i as int)==(owner,Origin::Factory(address,a.calls()),true),None=>b.size()==a.size()}
        }),
    {
        let x=match self.book.factory.as_mut(){Some(x)=>x,None=>return None};
        if x.0!=address{return None;}
        let ghost number=self.book.requests@;
        let t=x.1.serve(owner);
        proof {self.book.requests=Ghost(number+1); }
        let t=match t {Some(t)=>t,None=>return None};
        if t.where_at()!=owner{return None;}
        proof {
            assert(self.book.valid());
            assert forall|i:int| 0<=i<self.book.size() implies (#[trigger] self.book.dir(i)).1!=Origin::Factory(address,number)
                by {let c=old(self).state().slots@[i];}
        }
        self.book.insert(t,Ghost(Origin::Factory(address,number)))
    }
}
pub open spec fn completed(e:End)->bool {e==End::Matched}
pub open spec fn empty<T:Endpoint,F:Factory<T>>(s:Setup<T,F>)->bool {s.valid() && s.size()==0 && s.grants().is_none() && s.calls()==0 && s.log().len()==0}

impl<P:Primitives,J:Issuer,A:Authority,N:Initiator,I:Io,H:Handler,F:Factory<Cap<P,J,A,N,I,H>>>
 Port<Cap<P,J,A,N,I,H>,F>{
    // A public byte-derived name can select ANY slot, not just a locally minted name.
    // The checked service receives the actual endpoint removed from that stable slot.
    pub fn relay<W:Policy>(&mut self,index:usize,owner:usize,policy:&mut W)->(r:Option<End>)
        requires old(self).state().valid(),
        ensures ({let a=old(self).state();let b=final(self).state();
            &&& b.valid() && b.admissions()==a.admissions() && b.size()==a.size() && b.grants()==a.grants() && b.calls()==a.calls()
            &&& r.is_some()==(index<a.size() && a.dir(index as int).0==owner && a.dir(index as int).2)
            &&& match r {None=>b==a && final(policy).calls()==old(policy).calls(),Some(end)=>{
                &&& b.log()==a.log().push(Use{slot:index,owner,origin:a.dir(index as int).1,end})
                &&& b.dir(index as int)==(owner,a.dir(index as int).1,false)
                &&& forall|i:int| 0<=i<b.size() && i!=index ==> #[trigger] b.dir(i)==a.dir(i)
                &&& final(policy).calls()==old(policy).calls()+service::plan(end,owner)
                &&& end==End::Matched ==> exists|w:service::Witness<P,H,N>| #[trigger] w.offer.valid::<J,A,N>()
                    && w.offer.id()==owner && w.call.live.returned()==w.offer.returned() && w.call.live.tied(owner) && w.call.authentic()
            }}
        }),
    {
        if index>=self.book.slots.len() || self.book.slots[index].owner!=owner || self.book.slots[index].value.is_none(){return None;}
        let ghost initial=self.book;
        let cell=&mut self.book.slots[index];
        let cap=cell.value.take().unwrap();
        let out=service::run(cap,owner,policy);
        let end=match out {service::Run::Foreign(_)=>unreachable!(),service::Run::End(e,closed,w)=>{
            proof {if e==End::Matched {let v=w@.unwrap();assert(v.offer.valid::<J,A,N>() && v.call.authentic());}}
            e
        }};
        proof {
            self.book.history=Ghost(initial.log().push(Use{slot:index,owner,origin:initial.dir(index as int).1,end}));
            assert forall|i:int| 0<=i<initial.log().len() implies (#[trigger] initial.log()[i]).slot!=index by{
                let u=initial.log()[i];assert(initial.dir(u.slot as int).2==false);
            }
        }
        Some(end)
    }
}

// Recover an actual immutable birth from every charged service run, even if endpoints
// have identical owners, offers, public keys, artifact identities or returned labels.
pub proof fn origins<T:Endpoint,F:Factory<T>>(s:Setup<T,F>,i:int,j:int)
    requires s.valid(),0<=i<j<s.log().len(),
    ensures ({let a=s.log()[i];let b=s.log()[j];
        &&& a.slot!=b.slot && a.slot<s.size() && b.slot<s.size()
        &&& s.dir(a.slot as int)==(a.owner,a.origin,false) && s.dir(b.slot as int)==(b.owner,b.origin,false)
        &&& a.origin is Factory && b.origin is Factory ==> a.origin!=b.origin
    }),
{
    let a=s.log()[i];let b=s.log()[j];
    assert(s.dir(a.slot as int)==(a.owner,a.origin,false));
    assert(s.dir(b.slot as int)==(b.owner,b.origin,false));
    let x=s.slots@[a.slot as int];let y=s.slots@[b.slot as int];
}

// An injection into n numbered slots has at most n elements. Remove the
// highest numbered slot if occupied, swapping the final use into its place.
proof fn finite_slots(f:spec_fn(int)->usize,k:nat,n:nat)
    requires forall|i:int| 0<=i<k ==> #[trigger] f(i)<n,
        forall|i:int,j:int| 0<=i<j<k ==> #[trigger] f(i)!=#[trigger] f(j),
    ensures k<=n,
    decreases n,
{
    if k==0{return;}
    assert(f(0)<n);
    if exists|i:int| 0<=i<k && #[trigger] f(i)==n-1 {
        let at=choose|i:int| 0<=i<k && #[trigger] f(i)==n-1;
        let g=|i:int|if i==at {f(k-1)}else{f(i)};
        assert forall|i:int| 0<=i<k-1 implies #[trigger] g(i)<n-1 by {
            if i==at {assert(at<k-1);assert(f(at)!=f(k-1));}
            else if i<at {assert(f(i)!=f(at));}else{assert(f(at)!=f(i));}
        }
        assert forall|i:int,j:int| 0<=i<j<k-1 implies #[trigger] g(i)!=#[trigger] g(j) by{
            if i==at{assert(f(j)!=f(k-1));}else if j==at{assert(f(i)!=f(k-1));}
        }
        finite_slots(g,(k-1) as nat,(n-1) as nat);
    }else{
        finite_slots(f,k,(n-1) as nat);
    }
}
pub proof fn activation_budget<T:Endpoint,F:Factory<T>>(s:Setup<T,F>)
    requires s.valid(),
    ensures s.log().len()<=s.size(),
{
    let f=|i:int|s.log()[i].slot;
    assert forall|i:int| 0<=i<s.log().len() implies #[trigger] f(i)<s.size() by{
        let u=s.log()[i];
    }
    assert forall|i:int,j:int| 0<=i<j<s.log().len() implies #[trigger] f(i)!=#[trigger] f(j) by{
        origins(s,i,j);
    }
    finite_slots(f,s.log().len(),s.size());
}

// A physical occurrence matching can omit other activations. The two histories
// may use different slot ordinals and different endpoint implementations.
pub proof fn realized_occurrences<T:Endpoint,F:Factory<T>>(
    s:Setup<T,F>, events:Seq<(usize,End)>, at:Seq<int>)
    requires s.valid(),at.len()==events.len(),
        forall|i:int| 0<=i<at.len() ==> 0<=#[trigger] at[i]<s.log().len()
            && (s.log()[at[i]].owner,s.log()[at[i]].end)==events[i],
        forall|i:int,j:int| 0<=i<j<at.len() ==> #[trigger] at[i]!=#[trigger] at[j],
    ensures events.len()<=s.size()<=s.admissions()+s.calls(),
        forall|i:int,j:int| 0<=i<j<events.len() ==> s.log()[#[trigger] at[i]].slot!=s.log()[#[trigger] at[j]].slot,
{
    let f=|i:int|s.log()[at[i]].slot;
    assert forall|i:int| 0<=i<at.len() implies #[trigger] f(i)<s.size() by{
        assert(0<=at[i]<s.log().len());let u=s.log()[at[i]];
    }
    assert forall|i:int,j:int| 0<=i<j<at.len() implies #[trigger] f(i)!=#[trigger] f(j) by{
        assert(at[i]!=at[j]);if at[i]<at[j]{origins(s,at[i],at[j]);}else{origins(s,at[j],at[i]);}
    }
    finite_slots(f,at.len(),s.size());
}
}
