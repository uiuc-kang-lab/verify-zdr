use vstd::prelude::*;
use crate::{binding_game as game,binding_monitor::{Archive,Query},extraction::{self,Report},fork_mass,
    nitro_client::{Attested,Authority,Initiator},policy,probe::Port,receipt_gate::Epoch,same_digest,setup};

verus! {

pub struct Seen { pub nonce:[u8;32], pub report:Option<Report>, pub trial:Ghost<setup::Trial> }
impl Seen {
    pub open spec fn sound<A:Authority,N:Initiator>(&self)->bool {
        &&& self.trial@.nonce==self.nonce
        &&& self.report.is_some()==self.trial@.approval.is_some()
        &&& self.report.is_some()==>self.report.unwrap().sound::<A,N>(self.trial@)
        &&& self.report.is_some()==>self.report.unwrap().nonce==self.nonce
    }
}

// All public verification arguments are the actual completed input offered to
// this client. A stalled or absent call produces no Seen until it returns.
pub fn observe<A:Authority,N:Initiator>(v:&mut Attested<A,N>,policy:policy::Policy,
    n:&[u8;32],wire:&[u8],Ghost(epochs):Ghost<Seq<Epoch>>,Ghost(archive):Ghost<Archive>)->(out:Seen)
    ensures out.sound::<A,N>(),out.nonce==*n,out.trial@.offer==wire@,
        out.trial@.archive==archive,out.trial@.epochs==epochs,
{
    let (yes,t)=setup::test_offer(v,policy,n,wire,Ghost(epochs),Ghost(archive));
    let report=if yes {Some(extraction::extract::<A,N>(wire,n,t,Ghost(policy)))} else {None};
    Seen {nonce:*n,report,trial:t}
}

pub open spec fn slot(msg:Seq<u8>,inventory:Seq<Seq<u8>>)->Option<nat> {
    if inventory.contains(msg) {
        Some((choose|i:int|0<=i<inventory.len() && inventory[i]==msg) as nat)
    } else {None}
}

pub proof fn slot_range(msg:Seq<u8>,inventory:Seq<Seq<u8>>)
    requires inventory.contains(msg),
    ensures slot(msg,inventory).is_some(),slot(msg,inventory).unwrap()<inventory.len(),
        inventory[slot(msg,inventory).unwrap() as int]==msg,
{
    assert(exists|i:int|0<=i<inventory.len() && inventory[i]==msg);
    let j=choose|i:int|0<=i<inventory.len() && inventory[i]==msg;
    assert(0<=j<inventory.len());
}

// No extraction of a preassigned nonce from any of the opaque signed inputs.
pub open spec fn ticket(x:Option<Seen>,inventory:Seq<Seq<u8>>,w:nat)->fork_mass::Ticket {
    let label=if x.is_some() && x.unwrap().report.is_some() {
        slot(x.unwrap().report.unwrap().message@,inventory)
    } else {None};
    fork_mass::Ticket{slot:label,weight:w,nonce:if x.is_some(){x.unwrap().nonce}else{arbitrary::<[u8;32]>()}}
}
pub open spec fn charged(x:Seen,y:Seen,archive:Seq<Seq<u8>>)->bool {
    let a=ticket(Some(x),archive,1);let b=ticket(Some(y),archive,1);
    a.slot.is_some() && a.slot==b.slot && a.nonce!=b.nonce
}
pub open spec fn reusable(x:Seen,y:Seen)->bool {
    x.report.is_some() && y.report.is_some() && x.nonce!=y.nonce &&
        x.report.unwrap().message@==y.report.unwrap().message@
}
pub proof fn charged_reuses(x:Seen,y:Seen,archive:Seq<Seq<u8>>)
    requires charged(x,y,archive), ensures reusable(x,y),
{
    let a=x.report.unwrap().message@;let b=y.report.unwrap().message@;
    let i=choose|i:int|0<=i<archive.len() && archive[i]==a;
    let j=choose|j:int|0<=j<archive.len() && archive[j]==b;
    assert(i==j);
}

// Takes no archive, expected binding or response. The port is used once on a
// positive comparison, even when the two source certificates use different keys.
pub fn compare<A:Authority,N:Initiator,G:Port>(g:&mut G,x:&Seen,y:&Seen)->(hit:bool)
    requires x.sound::<A,N>(),y.sound::<A,N>(),
    ensures hit==reusable(*x,*y),
        forall|arc:Seq<Seq<u8>>| #[trigger]charged(*x,*y,arc)==>hit,
        !hit ==> final(g).calls()==old(g).calls(),
        hit ==> {
            let a=x.report.unwrap().preimage@;let b=y.report.unwrap().preimage@;
            &&& a!=b && N::digest(a)==N::digest(b)
            &&& final(g).calls()==old(g).calls().push(game::Call::Submit(Query::Compare(a,b)))
        },
{
    proof{assert forall|arc:Seq<Seq<u8>>| #[trigger]charged(*x,*y,arc) implies reusable(*x,*y) by {
        charged_reuses(*x,*y,arc);
    }}
    let a=match &x.report {None=>return false,Some(r)=>r};
    let b=match &y.report {None=>return false,Some(r)=>r};
    if same_digest(&x.nonce,&y.nonce) {proof{assert(x.nonce =~= y.nonce);}return false;}
    if !policy::same_bytes(&a.message,&b.message) {return false;}
    proof{
        extraction::common_statement::<A,N>(*a,*b,x.trial@,y.trial@);
        extraction::distinct_inputs::<A,N>(*a,*b,x.trial@,y.trial@);
    }
    g.compare(&a.preimage,&b.preimage);
    true
}

// The only primitive correspondence needed by this query is equality at the
// two submitted public inputs. Later events may extend the game prefix.
pub proof fn loss<N:Initiator>(calls:Seq<game::Call>,i:int,x:Seq<u8>,y:Seq<u8>,
    v:game::Verify,h:game::Hash256)
    requires 0<=i<calls.len(), calls[i]==game::Call::Submit(Query::Compare(x,y)),
        x!=y, N::digest(x)==N::digest(y),h(x)==N::digest(x),h(y)==N::digest(y),
    ensures game::lost(calls,v,h),
{
    let q=Query::Compare(x,y);
    assert(game::alarm(game::before(calls,i),q,v,h));
}
}
