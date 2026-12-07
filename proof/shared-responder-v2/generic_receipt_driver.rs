//! Drive each world's actual receipt endpoints under its own causal public policy.
//! Only the classified writer return enters the next public round.
use super::*;
use super::{original_recipient::Writers, receipt_policy::{self, FeedbackHost, Policy}};
use application_scheduler::PrivateResponse;
use mixed_receipt::{HostCall, Return};
use owned_application::{PrivatePort, PrivateResult, borrowed_ideal_receipt::retry_private_port::LegacyStep};
#[cfg(verus_keep_ghost)]
use {mixed_receipt::mixed_observer::visible,
     owned_application::borrowed_ideal_receipt::retry_private_port::quiet,
     application_scheduler::private_ports::ideal_port_events::Phase};

verus! {
pub open spec fn choice<P:Policy>(policy:P,signal:Seq<u8>)->Option<usize>{
    (policy.laws().choose)(policy.rounds(),signal)
}
pub open spec fn calls(raw:Option<Return>)->Seq<HostCall>{
    match raw {Some(ret)=>seq![ret.call()],None=>Seq::empty()}
}
pub open spec fn returned<P:Policy>(before:P,signal:Seq<u8>,window:Option<(bool,Seq<u8>)>,raw:Option<Return>)->bool{
    &&& raw.is_some()==(choice(before,signal).is_some() && super::callable_receipt(window))
    &&& raw matches Some(ret) ==> ({
        &&& choice(before,signal).is_some() && ret.exact(choice(before,signal).unwrap(),window)
        &&& receipt_policy::permitted(before.laws(),before.rounds(),signal,ret.call())
    })
}
pub open spec fn recorded<P:Policy>(before:P,after:P,signal:Seq<u8>,window:Option<(bool,Seq<u8>)>,raw:Option<Return>)->bool{
    &&& after.valid() && after.laws()==before.laws()
    &&& after.rounds()==before.rounds().push((signal,visible(raw)))
    &&& returned(before,signal,window,raw)
}

/// Account for the recorded host operation even when the returned physical prefix is empty.
proof fn physical<P:Policy,T:Host>(policy:P,signal:Seq<u8>,initial:T,final_host:T,
    window:Option<(bool,Seq<u8>)>,raw:Option<Return>)
    requires initial.events().len()==0,
        forall|c:HostCall| #[trigger] initial.allows(c)==receipt_policy::permitted(policy.laws(),policy.rounds(),signal,c),
        match choice(policy,signal){
            Some(s)=>mixed_receipt::observed(initial,final_host,s,window,raw),None=>final_host==initial && raw.is_none(),
        },
    ensures returned(policy,signal,window,raw),final_host.events()==calls(raw),
        final_host.events().len()==if raw.is_some(){1int}else{0int},
{
    if let Some(label)=choice(policy,signal){super::available_return(initial,final_host,label,window,raw);}
    match raw{
        Some(ret)=>{
            assert(initial.allows(ret.call()));
            assert(final_host.events() =~= seq![ret.call()]);
        },
        None=>{assert(final_host.events() =~= Seq::empty());},
    }
}

pub fn v2<'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>,Q:Policy>(
    app:&mut Sessions<'p,C,N,R,H,P>,policy:&mut Q,signal:&[u8],private:Option<usize>)
    ->(out:(Option<Return>,bool,Ghost<Option<PrivateResult<H>>>))
    requires old(app).valid(),old(policy).valid(),
    ensures final(app).valid(),final(app).log()==old(app).log(),
        recorded(*old(policy),*final(policy),signal@,
            match choice(*old(policy),signal@){Some(s)=>old(app).receipt_window(s),None=>None},out.0),
        out.1==out.2@.is_some(),private.is_none() ==> !out.1,
        choice(*old(policy),signal@).is_none() && private.is_none() ==> *final(app)==*old(app),
        choice(*old(policy),signal@).is_none() && private.is_some() ==> out.1==v2_recipient::ready(*old(app),private.unwrap()),
        out.2@ matches Some(v) ==> ({
            let s=private.unwrap();let p=final(app).seats()[s as int].port();
            &&& private==Some(v.order().socket()) && s<final(app).seats().len()
            &&& v.valid::<C>() && v.receipt().cut().is_prefix_of(final(app).log())
            &&& v.order().home()==p.address() && p.delivered().len()>0 && p.delivered().last()==v.response().produced().bytes()
            &&& final(app).seats()[s as int].account() is Ended
        }),
{
    let selected=policy.select(signal);
    let (raw,delivered,value)={
        let mut host=FeedbackHost::new(&*policy,signal);
        let ghost initial=host;
        let ghost window=match selected{Some(s)=>app.receipt_window(s),None=>None};
        let raw=match selected {
            Some(label)=>v2_recipient::step(app,label,&mut host,true,false).0,
            None=>None,
        };
        let (delivered,value)=match private{
            Some(label)=>{let (_,done,v)=v2_recipient::step(app,label,&mut host,false,true);(done,v)},
            None=>(false,Ghost(None)),
        };
        proof { physical(*policy,signal@,initial,host,window,raw); }
        (raw,delivered,value)
    };
    receipt_policy::record(policy,signal,&raw);
    (raw,delivered,value)
}

pub fn original<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler,Q:Policy>(
    writers:&mut Writers<'b>,ledger:&mut Ledger<'b,G,P,D,X,A>,policy:&mut Q,
    signal:&[u8],private:Option<usize>)->(out:(Option<Return>,Option<PrivateResponse>,Ghost<(Option<Grant>,LegacyStep)>))
    where G::Reply:SecondReply,
    requires old(writers).valid(),old(ledger).valid(),old(policy).valid(),
    ensures final(writers).valid(),final(ledger).valid(),
        recorded(*old(policy),*final(policy),signal@,
            match choice(*old(policy),signal@){Some(s)=>old(writers).window(old(ledger),s),None=>None},out.0),
        out.2@.0==match private{Some(s)=>old(writers).grant(s),None=>None},out.2@.1.returned==out.1,
        private.is_none() ==> out.1.is_none() && out.2@.1==quiet() && *final(writers)==*old(writers),
        choice(*old(policy),signal@).is_none() && private.is_none() ==> *final(ledger)==*old(ledger),
        out.1.is_none() ==> out.2@.1.observed.len()==0 && out.2@.1.authorized.len()==0 && final(writers).registrations()==old(writers).registrations(),
        out.2@.1.authorized==joint_port_delivery::completion_delta(old(ledger).log(),final(ledger).log()),
        out.1 matches Some(r) ==> ({
            let g=out.2@.0.unwrap();let p=out.2@.1;
            &&& private.is_some() && out.2@.0.is_some() && p.observed==joint_port_delivery::answer(g,r.record@)
            &&& if p.phase==Some(Phase::ValidatedOnly){p.authorized.len()==0}
                else{p.phase==Some(Phase::Completed) && p.authorized==p.observed}
        }),
{
    let selected=policy.select(signal);
    let (raw,value,delta)={
        let mut host=FeedbackHost::new(&*policy,signal);
        let ghost initial=host;
        let ghost window=match selected{Some(s)=>writers.window(ledger,s),None=>None};
        let raw=match selected{
            Some(label)=>writers.step(label,ledger,&mut host,true,false).0,
            None=>None,
        };
        let (value,delta)=match private{
            Some(label)=>{let (_,v,e)=writers.step(label,ledger,&mut host,false,true);(v,e)},
            None=>(None,Ghost((None,quiet()))),
        };
        proof { physical(*policy,signal@,initial,host,window,raw); }
        (raw,value,delta)
    };
    receipt_policy::record(policy,signal,&raw);
    (raw,value,delta)
}
}
