//! Each returned round executes one world's selected wire operation, then an
//! independently addressed private activation. The policy receives the wire observation.
use super::*;
use super::online_receipt_policy::Online;
use super::original_recipient::Writers;
use application_scheduler::PrivateResponse;
use mixed_receipt::Return;
use owned_application::{PrivatePort, PrivateResult, borrowed_ideal_receipt::retry_private_port::LegacyStep};
#[cfg(verus_keep_ghost)]
use {super::online_receipt_policy::selection, mixed_receipt::mixed_observer::visible,
     owned_application::borrowed_ideal_receipt::retry_private_port::quiet,
     application_scheduler::private_ports::ideal_port_events::Phase};

verus! {
pub open spec fn choice(policy:Online,enabled:bool)->Option<usize>{
    selection(policy.rounds(),enabled,policy.addresses().0,policy.addresses().1)
}
pub open spec fn recorded<T:Host>(before:Online,after:Online,enabled:bool,io:T,returned:T,
    window:Option<(bool,Seq<u8>)>,r:Option<Return>)->bool
{
    &&& after.valid() && after.addresses()==before.addresses()
    &&& after.rounds()==before.rounds().push((enabled,visible(r)))
    &&& match choice(before,enabled){
        Some(label)=>mixed_receipt::observed(io,returned,label,window,r),
        None=>returned==io && r.is_none(),
    }
    &&& returned.events().len()==io.events().len()+if r.is_some(){1int}else{0int}
    &&& r.is_some()==(choice(before,enabled).is_some() && super::callable_receipt(window))
}

pub fn v2<'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>,T:Host>(
    app:&mut Sessions<'p,C,N,R,H,P>,policy:&mut Online,host:&mut T,enabled:bool,private:Option<usize>)
    ->(out:(Option<Return>,bool,Ghost<Option<PrivateResult<H>>>))
    requires old(app).valid(),old(policy).valid(),
    ensures final(app).valid(),final(app).log()==old(app).log(),
        recorded(*old(policy),*final(policy),enabled,*old(host),*final(host),
            match choice(*old(policy),enabled){Some(s)=>old(app).receipt_window(s),None=>None},out.0),
        out.1==out.2@.is_some(),private.is_none() ==> !out.1,
        choice(*old(policy),enabled).is_none() && private.is_none() ==> *final(app)==*old(app),
        choice(*old(policy),enabled).is_none() && private.is_some() ==> out.1==v2_recipient::ready(*old(app),private.unwrap()),
        out.2@ matches Some(v) ==> ({
            let s=private.unwrap();let p=final(app).seats()[s as int].port();
            &&& private==Some(v.order().socket()) && s<final(app).seats().len()
            &&& v.valid::<C>() && v.receipt().cut().is_prefix_of(final(app).log())
            &&& v.order().home()==p.address() && p.delivered().len()>0 && p.delivered().last()==v.response().produced().bytes()
            &&& final(app).seats()[s as int].account() is Ended
        }),
{
    let selected=policy.select(enabled);
    let raw=match selected {
        Some(label)=>v2_recipient::step(app,label,host,true,false).0,
        None=>None,
    };
    let (delivered,value)=match private {
        Some(label)=>{let (_,done,v)=v2_recipient::step(app,label,host,false,true); (done,v)},
        None=>(false,Ghost(None)),
    };
    policy.returned(enabled,&raw);
    (raw,delivered,value)
}

pub fn original<'b,G:TrafficOracle,P:PublicProjection,D:Digest,X:Primitives,A:Handler,T:Host>(
    writers:&mut Writers<'b>,ledger:&mut Ledger<'b,G,P,D,X,A>,policy:&mut Online,host:&mut T,
    enabled:bool,private:Option<usize>)->(out:(Option<Return>,Option<PrivateResponse>,Ghost<(Option<Grant>,LegacyStep)>))
    where G::Reply:SecondReply,
    requires old(writers).valid(),old(ledger).valid(),old(policy).valid(),
    ensures final(writers).valid(),final(ledger).valid(),
        recorded(*old(policy),*final(policy),enabled,*old(host),*final(host),
            match choice(*old(policy),enabled){Some(s)=>old(writers).window(old(ledger),s),None=>None},out.0),
        out.2@.0==match private{Some(s)=>old(writers).grant(s),None=>None},out.2@.1.returned==out.1,
        private.is_none() ==> out.1.is_none() && out.2@.1==quiet() && *final(writers)==*old(writers),
        choice(*old(policy),enabled).is_none() && private.is_none() ==> *final(ledger)==*old(ledger),
        out.1.is_none() ==> out.2@.1.observed.len()==0 && out.2@.1.authorized.len()==0 && final(writers).registrations()==old(writers).registrations(),
        out.2@.1.authorized==joint_port_delivery::completion_delta(old(ledger).log(),final(ledger).log()),
        out.1 matches Some(r) ==> ({
            let g=out.2@.0.unwrap();let p=out.2@.1;
            &&& private.is_some() && out.2@.0.is_some() && p.observed==joint_port_delivery::answer(g,r.record@)
            &&& if p.phase==Some(Phase::ValidatedOnly){p.authorized.len()==0}
                else{p.phase==Some(Phase::Completed) && p.authorized==p.observed}
        }),
{
    let selected=policy.select(enabled);
    let raw=match selected{
        Some(label)=>{
            let raw=writers.step(label,ledger,host,true,false).0;
            proof { super::available_return(*old(host),*host,label,old(writers).window(old(ledger),label),raw); }
            raw
        },
        None=>None,
    };
    let (value,delta)=match private{
        Some(label)=>{ let (_,v,e)=writers.step(label,ledger,host,false,true); (v,e) },
        None=>(None,Ghost((None,quiet()))),
    };
    policy.returned(enabled,&raw);
    (raw,value,delta)
}
}
