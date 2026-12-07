// The earlier returns may come from other protected epochs after this draw.
use vstd::prelude::*;
use crate::{book,composition::Transport,coverage::{self,Row},effects::measured_prelude::{Run,Capture,connected},
    issuer::{Issuer,IssueEvent,Issuance,Return,epochs,signs},nitro_client::{Attested,Authority,Initiator},
    policy,setup,binding_monitor as mon};

verus! {
pub open spec fn append(earlier:Seq<Return>,cap:Capture)->Seq<Return>{
    match cap.ret{Some(r)=>earlier.push(r),None=>earlier}
}
pub open spec fn ordered<I:Issuer,A:Authority>(start:Seq<IssueEvent>,earlier:Seq<Return>,c:Capture)->bool{
    &&& coverage::timed(start,earlier,c.before)
    &&& forall|j:int| 0<=j<earlier.len() ==> #[trigger] earlier[j].observed::<I,A>()
}
proof fn trans(a:Seq<IssueEvent>,b:Seq<IssueEvent>,c:Seq<IssueEvent>)
    requires coverage::prefix(a,b),coverage::prefix(b,c),ensures coverage::prefix(a,c),
{assert(c.take(a.len() as int) =~= b.take(a.len() as int));}

// The real public client can check the offered bytes supplied to it. The
// typed cut fixes all returned issuer notes available at this observation.
pub fn approve<I:Issuer,A:Authority,N:Initiator,T:Transport>(
    frozen:book::Frozen,nonce:&[u8;32],p:&mut Attested<A,N>,expected:policy::Policy,
    wire:&[u8],run:&Run<T>,Ghost(start):Ghost<Seq<IssueEvent>>,Ghost(earlier):Ghost<Seq<Return>>,
    Ghost(leaves):Ghost<Set<Seq<u8>>>)->(out:(bool,Ghost<Row>))
    requires run.joined::<I,A>(),ordered::<I,A>(start,earlier,run.cap()),
    ensures out.0==(out.1@.test.approval is Some),coverage::admissible::<I,A,N>(frozen.pre(),out.1@),
        out.1@.test.nonce==*nonce,out.1@.test.offer==wire@,out.1@.at_draw==start,
        out.1@.at_test==run.cap().after,out.1@.returned==append(earlier,run.cap()),
{
    let ghost c=run.cap();let ghost rs=append(earlier,c);
    let ghost added=rs.map(|_:int,r:Return|r.issue);
    let ghost h=frozen.pre()+added;
    let (ok,test)=setup::test_offer(p,expected,nonce,wire,Ghost(epochs(h)),Ghost(mon::Archive{leaves,signs:signs(h)}));
    proof{
        trans(start,c.before,c.after);
        assert forall|j:int| 0<=j<rs.len() implies coverage::prefix(start,(#[trigger]rs[j]).before)
            && coverage::prefix(rs[j].after,c.after) && rs[j].observed::<I,A>() by {
            if j<earlier.len(){assert(rs[j]==earlier[j]);trans(rs[j].after,c.before,c.after);}
            else{assert(c.ret is Some && rs[j]==c.ret.unwrap());assert(c.after.take(c.after.len() as int) =~= c.after);}
        }
    }
    (ok,Ghost(Row{test:test@,returned:rs,at_draw:start,at_test:c.after}))
}

pub enum Source{Earlier(int),LocalStopped,LocalRetained}
pub open spec fn assigned<I:Issuer,A:Authority,T:Transport>(where_from:Source,earlier:Seq<Return>,x:Row,run:Run<T>)->bool{
    let c=run.cap();let a=x.test.approval.unwrap().0;
    match where_from {
        Source::Earlier(j)=>0<=j<earlier.len() && coverage::bound::<I,A>(earlier[j],x.test),
        Source::LocalStopped=>c.ret is Some && coverage::bound::<I,A>(c.ret.unwrap(),x.test) && run.live() is None,
        Source::LocalRetained=>{
            let r=c.ret.unwrap();let t=run.live().unwrap();let es=run.events();
            &&& c.ret is Some && coverage::bound::<I,A>(r,x.test) && run.live() is Some
            &&& t.session().key@==a.key@ && c.draw==Some(x.test.nonce)
            &&& c.slot==r.issue.offered.claim.context
            &&& es.len()==2 && connected(r,t,es[0].bytes(),es[1].bytes())
        },
    }
}

pub proof fn fresh_to_responder<I:Issuer,A:Authority,N:Initiator,T:Transport>(
    p:Seq<Issuance>,earlier:Seq<Return>,x:Row,run:Run<T>)->(source:Source)
    requires coverage::admissible::<I,A,N>(p,x),run.joined::<I,A>(),
        x.returned==append(earlier,run.cap()),x.at_test==run.cap().after,
        x.test.approval is Some,!setup::in_archive(epochs(p),x.test.nonce),!setup::exception::<A,N>(x.test),
    ensures assigned::<I,A,T>(source,earlier,x,run),
{
    coverage::accepted_origin::<I,A,N>(p,x);
    let j=coverage::bound_witness::<I,A,N>(p,x);
    assert(coverage::bound::<I,A>(x.returned[j],x.test));
    if j<earlier.len(){
        assert(x.returned[j]==earlier[j]);Source::Earlier(j)
    } else {
        assert(run.cap().ret is Some && x.returned[j]==run.cap().ret.unwrap());
        let r=run.cap().ret.unwrap();
        assert(r.issue.offered.claim.challenge =~= x.test.nonce);
        if run.live() is Some { Source::LocalRetained } else { Source::LocalStopped }
    }
}

pub proof fn exclusive<I:Issuer,A:Authority,N:Initiator,T:Transport>(
    p:Seq<Issuance>,earlier:Seq<Return>,x:Row,run:Run<T>)->(s:Source)
    requires coverage::admissible::<I,A,N>(p,x),run.joined::<I,A>(),
        x.returned==append(earlier,run.cap()),x.at_test==run.cap().after,
        x.test.approval is Some,!setup::in_archive(epochs(p),x.test.nonce),!setup::exception::<A,N>(x.test),
        forall|j:int| 0<=j<earlier.len() ==> (#[trigger]earlier[j]).issue.offered.claim.key@!=x.test.approval.unwrap().0.key@,
    ensures assigned::<I,A,T>(s,earlier,x,run), !(s is Earlier),
        (s is LocalRetained)==(run.live() is Some),
{
    let s=fresh_to_responder::<I,A,N,T>(p,earlier,x,run);
    if let Source::Earlier(j)=s{assert(earlier[j].issue.offered.claim.key@!=x.test.approval.unwrap().0.key@);}
    s
}
pub proof fn wrong_epoch<I:Issuer,A:Authority,T:Transport,U:Transport>(a:Run<T>,b:Run<U>)
    requires a.joined::<I,A>(),b.joined::<I,A>(),a.cap().ret is Some,b.cap().ret is Some,
        a.cap().slot!=b.cap().slot || coverage::prefix(a.cap().after,b.cap().before),
    ensures a.cap().ret!=b.cap().ret,
{
    let r=a.cap().ret.unwrap();let c=r.issue.offered.claim;
    assert(r.after==r.before+crate::issuer::issued_events(c,Some(r.issue.offered.bytes@.skip(176))));
    assert(crate::issuer::issued_events(c,Some(r.issue.offered.bytes@.skip(176))).len()==2);
}
}
