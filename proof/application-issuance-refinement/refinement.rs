// Public input to the restricted issuance capability used by the selected setup.
pub mod issuance_refinement {
use super::*;
use confined_boundary::{offer,preimage};
use multi_context::{self as mc, PublicAttempt, Request, ResultCode};
use public_context::{self as pc, Claim, Issuer, IssueEvent, Mode, Operation, Published};
use query_driver::{Action,Command,Feedback,Input};

verus! {

pub open spec fn represents(a:[u8;32],bytes:Seq<u8>) -> bool { a@==bytes }
pub open spec fn fixed(bytes: Seq<u8>) -> [u8;32] {
    choose|a:[u8;32]| #[trigger] represents(a,bytes)
}

pub proof fn fixed_array(a:[u8;32])
    ensures fixed(a@) == a,
{
    assert(represents(a,a@));
    assert(exists|b:[u8;32]| #[trigger] represents(b,a@));
    assert(represents(fixed(a@),a@));
    assert(fixed(a@) =~= a);
}

// Fresh has Start/Output before Epoch. Next starts immediately with Epoch.
pub open spec fn query<I:Issuer>(m:Mode, challenge:Bytes, fields:[[u8;32];4],
    req:u32, rsp:u32, orders:pc::Orders, packets:Seq<Published>) -> Option<Claim>
{
    let k = m.before_context() as int;
    let feedback = 2*k+2;
    if orders.len() <= feedback || packets.len() <= k || challenge.len() != 32 {
        None
    } else {
        let row = packets[k];
        let id = row.wire.call.context;
        if row.wire.call != pc::ask(Input::Context,id) || row.reply.is_none()
            || row.reply.unwrap().len() != 32
            || orders[feedback] != (Command::Feedback(Input::Context,id,Feedback::Output), Action::Recorded) {
            None
        } else {
            Some(pc::requested::<I>(id,fixed(challenge),fixed(row.reply.unwrap()),fields,req,rsp))
        }
    }
}

// Executable public predictor. No issuer instance, decision, offer, status, transcript
// suffix, application command or enclave-side data is passed to it.
pub fn prepare<I:Issuer>(m:Mode, r:&Request, history:&pc::PublicHistory) -> (out:Option<Claim>)
    ensures out == query::<I>(m,r.challenge@,r.deployment,r.request,r.response,history.events@,history.rows()),
{
    let (k,feedback) = match m { Mode::Fresh => (1usize,4usize), Mode::Next => (0,2) };
    assert(k==m.before_context() && feedback==2*m.before_context()+2);
    reveal(query);
    if history.events.len() <= feedback || history.packets.len() <= k || r.challenge.len()!=32 {
        return None;
    }
    let row = &history.packets[k];
    assert(history.rows()[k as int] == row.row());
    let id = row.call.context;
    assert(row.row().wire.call == row.call);
    if !matches!(row.call.channel,Input::Context) || row.call.session != 0 {
        assert(row.call != pc::ask(Input::Context,id));
        return None;
    }
    assert(row.call == pc::ask(Input::Context,id));
    let raw_key = match &row.reply { Some(bytes) => bytes, None => return None };
    assert(row.row().reply == Some(raw_key@));
    if raw_key.len()!=32 { return None; }
    match history.events[feedback] {
        (Command::Feedback(Input::Context,ctx,Feedback::Output),Action::Recorded) if ctx==id => {},
        _ => return None,
    }
    assert(history.events@[feedback as int] ==
        (Command::Feedback(Input::Context,id,Feedback::Output),Action::Recorded));
    let challenge=offer::digest(&r.challenge,0);
    let key=offer::digest(raw_key,0);
    proof {
        assert(challenge@ =~= r.challenge@);
        assert(key@ =~= raw_key@);
        fixed_array(challenge);
        fixed_array(key);
    }
    let identity=I::hash(&preimage::deployment(&r.deployment));
    let binding=I::hash(&preimage::binding(&challenge,&key,&identity));
    assert(fixed(r.challenge@)==challenge && fixed(raw_key@)==key);
    assert(query::<I>(m,r.challenge@,r.deployment,r.request,r.response,history.events@,history.rows())==
        Some(pc::requested::<I>(id,challenge,key,r.deployment,r.request,r.response)));
    Some(Claim{context:id,challenge,key,deployment:r.deployment,request:r.request,response:r.response,binding})
}

// Two continuations of any reached pre-issuance prefix give the same decision.
pub proof fn prefix<I:Issuer>(m:Mode,r:Request,os:pc::Orders,ps:Seq<Published>,
    extra_orders:pc::Orders, extra_packets:Seq<Published>)
    requires os.len() >= 2*m.before_context()+3, ps.len() >= m.before_context()+1,
    ensures query::<I>(m,r.challenge@,r.deployment,r.request,r.response,os,ps) ==
        query::<I>(m,r.challenge@,r.deployment,r.request,r.response,os+extra_orders,ps+extra_packets),
{}

pub enum VisibleOperation {
    Authorization(bool),
    Unavailable,
    Malformed,
    Evidence(Bytes),
}
pub struct VisibleEvent { pub claim:Claim, pub op:VisibleOperation }

pub open spec fn visible(e:IssueEvent) -> VisibleEvent {
    VisibleEvent{claim:e.claim,op:match e.operation {
        Operation::Authorize(ok) => VisibleOperation::Authorization(ok),
        Operation::Document(None) => VisibleOperation::Unavailable,
        Operation::Document(Some(d)) => if d.len()==0 || d.len()>offer::MAX_EVIDENCE {
            VisibleOperation::Malformed
        } else { VisibleOperation::Evidence(d) },
    }}
}
pub open spec fn view(es:Seq<IssueEvent>) -> Seq<VisibleEvent> {
    es.map(|_:int,e:IssueEvent| visible(e))
}
pub open spec fn segment<I:Issuer>(m:Mode,a:PublicAttempt) -> Seq<VisibleEvent> {
    let prepared=query::<I>(m,a.challenge,a.deployment,a.request,a.response,a.orders,a.packets);
    match prepared {
        None => Seq::empty(),
        Some(c) => {
            let permitted = a.result != ResultCode::Denied;
            let first = VisibleEvent{claim:c,op:VisibleOperation::Authorization(permitted)};
            if !permitted { seq![first] }
            else {
                let op = match a.result {
                    ResultCode::IssueFailed => VisibleOperation::Unavailable,
                    ResultCode::BadEvidence => VisibleOperation::Malformed,
                    _ => VisibleOperation::Evidence(a.offer.unwrap().1.skip(176)),
                };
                seq![first, VisibleEvent{claim:c,op}]
            }
        }
    }
}
// Issuance component of the ideal world's existing Propose / Publish interface.
pub struct SetupPrefix {
    pub mode:Mode, pub challenge:Bytes, pub fields:[[u8;32];4], pub req:u32, pub rsp:u32,
    pub orders:pc::Orders, pub packets:Seq<Published>,
}
pub open spec fn directive<I:Issuer>() -> Propose<(),SetupPrefix,(),Option<Claim>> {
    |_:(),a:SetupPrefix,_:()| query::<I>(a.mode,a.challenge,a.fields,a.req,a.rsp,a.orders,a.packets)
}
pub enum Return { Denied, Missing, Malformed, Evidence(Bytes) }
pub open spec fn disclose() -> Publish<(),SetupPrefix,Option<Claim>,Return,(),Seq<VisibleEvent>> {
    |_:(),_:SetupPrefix,c:Option<Claim>,result:Return,_:()| ((),match c {
        None=>Seq::empty(),
        Some(claim)=>{
            let first=VisibleEvent{claim,op:VisibleOperation::Authorization(!(result is Denied))};
            match result {
                Return::Denied=>seq![first],
                Return::Missing=>seq![first,VisibleEvent{claim,op:VisibleOperation::Unavailable}],
                Return::Malformed=>seq![first,VisibleEvent{claim,op:VisibleOperation::Malformed}],
                Return::Evidence(d)=>seq![first,VisibleEvent{claim,op:VisibleOperation::Evidence(d)}],
            }
        }
    })
}
pub open spec fn inputs(m:Mode,a:PublicAttempt) -> SetupPrefix {
    SetupPrefix{mode:m,challenge:a.challenge,fields:a.deployment,req:a.request,rsp:a.response,
        orders:a.orders.take(if a.orders.len()<2*m.before_context()+3 {a.orders.len() as int}
                            else {(2*m.before_context()+3) as int}),
        packets:a.packets.take(if a.packets.len()<m.before_context()+1 {a.packets.len() as int}
                              else {(m.before_context()+1) as int})}
}
// The functionality and publisher receive only through the Context/Output
// acknowledgement. Even a malicious continuation cannot supply an offer here.
pub proof fn cut<I:Issuer>(m:Mode,a:PublicAttempt)
    ensures directive::<I>()((),inputs(m,a),())==
        query::<I>(m,a.challenge,a.deployment,a.request,a.response,a.orders,a.packets),
        inputs(m,a).orders.len()<=2*m.before_context()+3,
        inputs(m,a).packets.len()<=m.before_context()+1,
{}
pub open spec fn returned(a:PublicAttempt) -> Return {
    match a.result {
        ResultCode::Denied=>Return::Denied,
        ResultCode::IssueFailed=>Return::Missing,
        ResultCode::BadEvidence=>Return::Malformed,
        _=>match a.offer { Some((_,wire))=>Return::Evidence(wire.skip(176)), None=>Return::Missing },
    }
}
pub open spec fn legal_release<I:Issuer>(m:Mode,a:PublicAttempt) -> bool {
    directive::<I>()((),inputs(m,a),()).is_some() ==> (a.result==ResultCode::Denied
        || a.result==ResultCode::IssueFailed || a.result==ResultCode::BadEvidence || a.offer.is_some())
}
pub open spec fn legal_history<I:Issuer>(xs:Seq<PublicAttempt>) -> bool {
    forall|i:int| 0<=i<xs.len() ==> legal_release::<I>(mc::mode(i),#[trigger] xs[i])
}
pub proof fn ideal_round<I:Issuer,F,U,K>(m:Mode,a:PublicAttempt,f:F,private:U,coin:K,
    functionality:Functionality<F,U,SetupPrefix,Option<Claim>,K,Return>)
    requires ({
        let p=inputs(m,a); let q=directive::<I>()((),p,());
        &&& q.is_some() ==> (a.result==ResultCode::Denied || a.result==ResultCode::IssueFailed
            || a.result==ResultCode::BadEvidence || a.offer.is_some())
        &&& q.is_some() ==> functionality(f,private,p,q,coin).1==returned(a)
    }),
    ensures ({
        let p=inputs(m,a); let q=directive::<I>()((),p,());
        let step=ideal(directive::<I>(),functionality,disclose())((f,()),private,p,(coin,()));
        &&& step.1==segment::<I>(m,a)
        &&& step.2==functionality(f,private,p,q,coin).2
    }),
{
    let p=inputs(m,a);
    cut::<I>(m,a);
    if directive::<I>()((),p,()).is_some() {
        match a.result {
            ResultCode::Denied=>{}, ResultCode::IssueFailed=>{}, ResultCode::BadEvidence=>{}, _=>{},
        }
    }
}
pub open spec fn history<I:Issuer>(xs:Seq<PublicAttempt>) -> Seq<VisibleEvent>
    decreases xs.len(),
{
    if xs.len()==0 { Seq::empty() } else {
        history::<I>(xs.drop_last())+segment::<I>(mc::mode(xs.len() as int-1),xs.last())
    }
}
pub open spec fn reached(s:pc::Status) -> bool {
    s is Denied || s is IssueFailed || s is BadEvidence || s.offered().is_some()
}

pub proof fn record<I:Issuer>(m:Mode,a:mc::Attempt,before:Seq<IssueEvent>,after:Seq<IssueEvent>)
    requires ({
        let r=a.request;
        let q=query::<I>(m,r.challenge@,r.deployment,r.request,r.response,a.history.events@,a.history.rows());
        &&& q.is_some()==reached(a.status)
        &&& pc::provider_path::<I>(m,&a.status,a.history.rows(),before,after,r.challenge@,r.deployment,r.request,r.response)
        &&& match a.status.offered() { Some(o)=>o.valid::<I>(),None=>true }
    }),
    ensures view(after)==view(before)+segment::<I>(m,mc::projection(a)),legal_release::<I>(m,mc::projection(a)),
{
    cut::<I>(m,mc::projection(a));
    if !reached(a.status) {
        assert(view(before)+segment::<I>(m,mc::projection(a)) =~= view(before));
        return;
    }
    let c=after[before.len() as int].claim;
    fixed_array(c.challenge);
    fixed_array(c.key);
    let r=a.request;
    assert(query::<I>(m,r.challenge@,r.deployment,r.request,r.response,a.history.events@,a.history.rows())==Some(c));
    match a.status {
        pc::Status::Denied => {},
        pc::Status::IssueFailed => {},
        pc::Status::BadEvidence => {},
        _ => {
            let o=a.status.offered().unwrap();
            assert(0 < o.bytes@.skip(176).len() <= offer::MAX_EVIDENCE);
        },
    }
    assert(view(after) =~= view(before)+segment::<I>(m,mc::projection(a)));
}

// Connect the ideal interface directly to the original provider's operations.
// On a reached call only the provider's normalized result is required.
pub proof fn reached_ideal_round<I:Issuer,F,U,K>(m:Mode,a:mc::Attempt,before:Seq<IssueEvent>,
    after:Seq<IssueEvent>,f:F,u:U,k:K,func:Functionality<F,U,SetupPrefix,Option<Claim>,K,Return>)
    requires ({
        let r=a.request; let p=inputs(m,mc::projection(a));
        &&& query::<I>(m,r.challenge@,r.deployment,r.request,r.response,a.history.events@,a.history.rows()).is_some()
             ==reached(a.status)
        &&& pc::provider_path::<I>(m,&a.status,a.history.rows(),before,after,r.challenge@,r.deployment,r.request,r.response)
        &&& match a.status.offered() { Some(o)=>o.valid::<I>(),None=>true }
        &&& reached(a.status) ==> func(f,u,p,directive::<I>()((),p,()),k).1==returned(mc::projection(a))
    }),
    ensures ({
        let p=inputs(m,mc::projection(a)); let q=directive::<I>()((),p,());
        let step=ideal(directive::<I>(),func,disclose())((f,()),u,p,(k,()));
        &&& view(after)==view(before)+step.1
        &&& step.2==func(f,u,p,q,k).2
    }),
{
    cut::<I>(m,mc::projection(a));
    record::<I>(m,a,before,after);
    ideal_round::<I,F,U,K>(m,mc::projection(a),f,u,k,func);
}

pub proof fn extend<I:Issuer>(prev:Seq<mc::Attempt>,next:Seq<mc::Attempt>,prior:Seq<IssueEvent>,
    before:Seq<IssueEvent>,after:Seq<IssueEvent>)
    requires next.len()>0, next.drop_last()==prev,
        legal_history::<I>(mc::public(prev)),legal_release::<I>(mc::mode(prev.len() as int),mc::projection(next.last())),
        view(before)==view(prior)+history::<I>(mc::public(prev)),
        view(after)==view(before)+segment::<I>(mc::mode(prev.len() as int),mc::projection(next.last())),
    ensures view(after)==view(prior)+history::<I>(mc::public(next)),legal_history::<I>(mc::public(next)),
{
    assert forall|i:int| 0<=i<next.len() implies
        legal_release::<I>(mc::mode(i),#[trigger] mc::public(next)[i]) by {
        if i<prev.len(){assert(mc::public(next)[i]==mc::public(prev)[i]);}
        else{assert(mc::public(next)[i]==mc::projection(next.last()));}
    }
    assert(mc::public(next).drop_last() =~= mc::public(prev));
    assert(mc::public(next).last()==mc::projection(next.last()));
    assert(view(after) =~= view(prior)+history::<I>(mc::public(next)));
}

// Stateful ideal issuer driven by the reached public prefixes. Neither its
// actions nor its public outputs read the real provider's return or the future.
pub open spec fn replay<I:Issuer,F,U,K>(f:F,func:Functionality<F,U,SetupPrefix,Option<Claim>,K,Return>,
    xs:Seq<PublicAttempt>,private:Seq<U>,coins:Seq<K>,n:nat) -> (F,Seq<VisibleEvent>)
    decreases n,
{
    if n==0 {(f,Seq::empty())} else {
        let k=n as int-1;
        let (prior,events)=replay::<I,F,U,K>(f,func,xs,private,coins,k as nat);
        let p=inputs(mc::mode(k),xs[k]);
        let step=ideal(directive::<I>(),func,disclose())((prior,()),private[k],p,(coins[k],()));
        (step.0.0,events+step.1)
    }
}
pub open spec fn agrees<I:Issuer,F,U,K>(f:F,func:Functionality<F,U,SetupPrefix,Option<Claim>,K,Return>,
    xs:Seq<PublicAttempt>,private:Seq<U>,coins:Seq<K>,i:int) -> bool {
    let state=replay::<I,F,U,K>(f,func,xs,private,coins,i as nat).0;
    let p=inputs(mc::mode(i),xs[i]);
    let q=directive::<I>()((),p,());
    q.is_some() ==> func(state,private[i],p,q,coins[i]).1==returned(xs[i])
}
pub proof fn stateful<I:Issuer,F,U,K>(f:F,func:Functionality<F,U,SetupPrefix,Option<Claim>,K,Return>,
    xs:Seq<PublicAttempt>,private:Seq<U>,coins:Seq<K>,n:nat)
    requires n<=xs.len(),n<=private.len(),n<=coins.len(),legal_history::<I>(xs),
        forall|i:int| 0<=i<n ==> #[trigger] agrees::<I,F,U,K>(f,func,xs,private,coins,i),
    ensures replay::<I,F,U,K>(f,func,xs,private,coins,n).1==history::<I>(xs.take(n as int)),
    decreases n,
{
    let h=xs.take(n as int);
    if n>0 {
        let i=n as int-1;
        stateful::<I,F,U,K>(f,func,xs,private,coins,i as nat);
        let state=replay::<I,F,U,K>(f,func,xs,private,coins,i as nat).0;
        assert(agrees::<I,F,U,K>(f,func,xs,private,coins,i));
        ideal_round::<I,F,U,K>(mc::mode(i),xs[i],state,private[i],coins[i],func);
        assert(h.last()==xs[i]);
        assert(h.drop_last() =~= xs.take(i));
    }
}
// A discrepancy in the normalized issuer log must arise at a reached query.
// The differing result is evaluated at the functionality's actual evolving
// state, not an independent per-round marginal.
pub proof fn differing_setup<I:Issuer,F,U,K>(f:F,func:Functionality<F,U,SetupPrefix,Option<Claim>,K,Return>,
    xs:Seq<PublicAttempt>,private:Seq<U>,coins:Seq<K>,before:Seq<IssueEvent>,after:Seq<IssueEvent>)
    requires xs.len()<=private.len(),xs.len()<=coins.len(),legal_history::<I>(xs),
        view(after)==view(before)+history::<I>(xs),
        view(after)!=view(before)+replay::<I,F,U,K>(f,func,xs,private,coins,xs.len()).1,
    ensures exists|i:int| 0<=i<xs.len() && !(#[trigger] agrees::<I,F,U,K>(f,func,xs,private,coins,i))
        && directive::<I>()((),inputs(mc::mode(i),xs[i]),()).is_some(),
{
    if forall|i:int| 0<=i<xs.len() ==> #[trigger] agrees::<I,F,U,K>(f,func,xs,private,coins,i) {
        stateful::<I,F,U,K>(f,func,xs,private,coins,xs.len());
        assert(xs.take(xs.len() as int) =~= xs);
    }
    let i=choose|i:int| 0<=i<xs.len() && !(#[trigger] agrees::<I,F,U,K>(f,func,xs,private,coins,i));
    assert(directive::<I>()((),inputs(mc::mode(i),xs[i]),()).is_some());
}

pub proof fn call_budget<I:Issuer>(h:Seq<PublicAttempt>)
    ensures history::<I>(h).len()<=2*h.len(),
    decreases h.len(),
{
    if h.len()>0 {
        call_budget::<I>(h.drop_last());
        assert(segment::<I>(mc::mode(h.len() as int-1),h.last()).len()<=2);
    }
}

// Any future continuation extends the already reconstructible history.
pub proof fn irrevocable<I:Issuer>(xs:Seq<PublicAttempt>,i:int)
    requires 0<=i<=xs.len(),
    ensures history::<I>(xs.take(i)).is_prefix_of(history::<I>(xs)),
    decreases xs.len()-i,
{
    if i==xs.len() { assert(xs.take(i) =~= xs); }
    else {
        irrevocable::<I>(xs.drop_last(),i);
        assert(xs.drop_last().take(i) =~= xs.take(i));
        let past=history::<I>(xs.take(i));
        let prior=history::<I>(xs.drop_last());
        assert(history::<I>(xs).take(past.len() as int) =~= past);
    }
}

pub proof fn same_observation<I:Issuer>(x:Seq<PublicAttempt>,y:Seq<PublicAttempt>,
    past1:Seq<IssueEvent>,end1:Seq<IssueEvent>,past2:Seq<IssueEvent>,end2:Seq<IssueEvent>)
    requires x==y, view(end1)==view(past1)+history::<I>(x), view(end2)==view(past2)+history::<I>(y),
    ensures view(end1).skip(past1.len() as int)==view(end2).skip(past2.len() as int),
{
    assert(view(end1).skip(past1.len() as int) =~= history::<I>(x));
    assert(view(end2).skip(past2.len() as int) =~= history::<I>(y));
}
} // verus!
}
