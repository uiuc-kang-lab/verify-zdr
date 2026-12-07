//! Exclusive supervisor's direct-slot-v1 private handoff. The single consumer
//! and the slot are protected. Scheduler stops may occur between any two cuts.
#[path = "mailbox_owner.rs"]
pub(crate) mod owner;
use vstd::prelude::*;

verus! {

pub enum Cut {
    Receipt { qualified:bool, bit:bool }, GatePassed, WaitReturned(bool), ChildStatus(int),
    PublishSlot, ReceiverFailed, Announce, TakeSlot, ConsumerFailed,
    DecodeReturned(Option<Seq<u8>>), Other,
}
pub enum Phase { Receiving, Gate, Wait, Join, Authorized, Published, Failed, Announced, Closed }
pub struct State {
    pub phase:Phase,
    pub slot:Option<Seq<u8>>,
    pub takes:nat,
    pub input:Option<Seq<u8>>,
    pub consumer_open:bool,
    // Semantic decoder result, including successful empty. A forwarded pipe can
    // reveal a partial prefix before the decoder returns; such recipient
    // observations remain in the residual view carried by projection().
    pub decoded:Option<Seq<u8>>,
}
pub open spec fn initial() -> State {
    State {phase:Phase::Receiving,slot:None,takes:0,input:None,consumer_open:true,decoded:None}
}
pub open spec fn step(s:State,c:Cut,frozen:Option<Seq<u8>>) -> State {
    match (s.phase,c) {
        (_,Cut::ConsumerFailed) => State {consumer_open:false,..s},
        (Phase::Receiving,Cut::Receipt {qualified,bit}) => State {
            phase:if qualified && bit && frozen.is_some() {Phase::Gate} else {Phase::Failed},..s},
        (Phase::Gate,Cut::GatePassed) => State {phase:Phase::Wait,..s},
        (Phase::Wait,Cut::WaitReturned(ready)) => State {
            phase:if ready {Phase::Join} else {Phase::Failed},..s},
        (Phase::Join,Cut::ChildStatus(code)) => State {
            phase:if code==0 {Phase::Authorized} else {Phase::Failed},..s},
        (Phase::Authorized,Cut::PublishSlot) => State {phase:Phase::Published,slot:frozen,..s},
        (Phase::Receiving | Phase::Gate | Phase::Wait | Phase::Join | Phase::Authorized,
            Cut::ReceiverFailed) => State {phase:Phase::Failed,..s},
        // The finally announcement releases the waiter on failure as well.
        // Once the immutable reference has been stored it survives the receiver.
        (Phase::Published | Phase::Failed,Cut::Announce) => State {phase:Phase::Announced,..s},
        (Phase::Announced,Cut::TakeSlot) if s.consumer_open => State {
            phase:Phase::Closed,input:s.slot,takes:if s.slot.is_some() {s.takes+1} else {s.takes},
            slot:None,..s},
        (Phase::Closed,Cut::DecodeReturned(result)) if s.consumer_open && s.input.is_some() =>
            State {consumer_open:false,decoded:result,..s},
        _ => s,
    }
}
pub open spec fn run(t:Seq<Cut>,frozen:Option<Seq<u8>>) -> State decreases t.len() {
    if t.len()==0 {initial()} else {step(run(t.drop_last(),frozen),t.last(),frozen)}
}

pub proof fn stopped(t:Seq<Cut>,frozen:Option<Seq<u8>>)
    ensures ({
        let s=run(t,frozen);
        &&& s.takes == (if s.input.is_some() {1nat} else {0nat})
        &&& s.input.is_some() ==> s.phase is Closed && s.input==frozen
        &&& s.slot.is_some() ==> (s.phase is Published || s.phase is Announced) && s.slot==frozen
        &&& s.phase is Published ==> s.slot.is_some()
        &&& s.decoded.is_some() ==> s.input.is_some() && !s.consumer_open
        &&& (s.input.is_some() || s.slot.is_some()) ==> t.contains(Cut::PublishSlot)
        &&& (s.input.is_some() || s.slot.is_some() || s.phase is Authorized) ==> t.contains(Cut::ChildStatus(0))
        &&& (s.input.is_some() || s.slot.is_some() || s.phase is Authorized || s.phase is Join)
            ==> t.contains(Cut::WaitReturned(true))
        &&& (s.input.is_some() || s.slot.is_some() || s.phase is Authorized || s.phase is Join || s.phase is Wait)
            ==> t.contains(Cut::GatePassed)
        &&& (s.input.is_some() || s.slot.is_some() || s.phase is Authorized || s.phase is Join
                || s.phase is Wait || s.phase is Gate)
            ==> frozen.is_some() && t.contains(Cut::Receipt {qualified:true,bit:true})
        &&& (s.input.is_some() || s.phase is Announced || s.phase is Closed) ==> t.contains(Cut::Announce)
        &&& s.input.is_some() ==> t.contains(Cut::TakeSlot)
    })
    decreases t.len()
{
    if t.len()>0 {
        let p=t.drop_last();
        stopped(p,frozen);
        assert(p.push(t.last()) =~= t);
        assert forall|c:Cut| p.contains(c) || c==t.last() implies t.contains(c) by {
            if p.contains(c) {
                let i=choose|i:int| 0<=i<p.len() && p[i]==c;
                assert(t[i]==c);
            } else {assert(t[t.len() as int-1]==c);}
        }
    }
}

// For a qualified receipt the supervisor retains its pidfd through the gate.
// It starts the same read-set wait for either bit, and checks child status only
// after readability. A stop can leave either operation pending.
pub open spec fn sender_exit_suffix(gated:bool,ready:Option<bool>,status:Option<int>) -> Seq<Cut> {
    if !gated { seq![] } else {
        let gate=seq![Cut::GatePassed];
        match ready {
            None => gate,
            Some(r) => {
                let waited=gate.push(Cut::WaitReturned(r));
                match status {
                    Some(code) if r => waited.push(Cut::ChildStatus(code)),
                    _ => waited,
                }
            },
        }
    }
}

pub proof fn uniform_sender_join(bit:bool,gated:bool,ready:Option<bool>,status:Option<int>,
    frozen:Option<Seq<u8>>)
    ensures ({
        let ops=sender_exit_suffix(gated,ready,status);
        let cuts=seq![Cut::Receipt{qualified:true,bit}]+ops;
        let s=run(cuts,frozen);
        &&& ops.contains(Cut::GatePassed)==gated
        &&& (forall|r:bool| ops.contains(Cut::WaitReturned(r)) == (gated && ready==Some(r)))
        &&& (forall|c:int| ops.contains(Cut::ChildStatus(c)) == (gated && ready==Some(true) && status==Some(c)))
        &&& (s.phase is Authorized)==(bit && frozen.is_some() && gated && ready==Some(true) && status==Some(0int))
        &&& s.slot.is_none() && s.input.is_none()
        &&& step(s,Cut::PublishSlot,frozen).slot==
            (if bit && gated && ready==Some(true) && status==Some(0int) {frozen} else {None})
    })
{
    reveal_with_fuel(run,5);
    let ops=sender_exit_suffix(gated,ready,status);
    let start=seq![Cut::Receipt{qualified:true,bit}];
    if !gated {
        assert(start+ops =~= start);
    } else if ready.is_none() {
        assert(start+ops =~= start.push(Cut::GatePassed));
    } else {
        let r=ready.unwrap();
        let waited=start.push(Cut::GatePassed).push(Cut::WaitReturned(r));
        if r && status.is_some() {
            assert(start+ops =~= waited.push(Cut::ChildStatus(status.unwrap())));
        } else {assert(start+ops =~= waited);}
    }
}

// Later status checks, publication attempts or another receipt cannot reopen
// an epoch whose first qualified receipt was zero.
pub proof fn zero_sender_prefix(t:Seq<Cut>,frozen:Option<Seq<u8>>)
    ensures ({
        let s=run(seq![Cut::Receipt{qualified:true,bit:false}]+t,frozen);
        &&& s.phase is Failed || s.phase is Announced || s.phase is Closed
        &&& s.slot.is_none() && s.input.is_none() && s.decoded.is_none() && s.takes==0
    })
    decreases t.len()
{
    let start=seq![Cut::Receipt{qualified:true,bit:false}];
    if t.len()==0 {
        assert(start+t =~= start);
        reveal_with_fuel(run,2);
    } else {
        zero_sender_prefix(t.drop_last(),frozen);
        assert((start+t).drop_last() =~= start+t.drop_last());
        assert((start+t).last()==t.last());
    }
}

// Physical decoder slot. A completed zero gate can install only the dummy.
// A semantic refusal has already been announced. Changing the sender's
// ordinary exit from 1 to 0 at any later cut cannot open the private slot.
pub open spec fn joined_refusal_status(t:Seq<Cut>)->Seq<Cut> {
    t.map(|_i:int,c:Cut| if c==Cut::ChildStatus(1) {Cut::ChildStatus(0)} else {c})
}

pub proof fn joined_refusal_state(t:Seq<Cut>,frozen:Option<Seq<u8>>)
    ensures ({
        let start=seq![Cut::Receipt{qualified:true,bit:false}];
        run(start+t,frozen)==run(start+joined_refusal_status(t),frozen)
    }),
    decreases t.len()
{
    if t.len()>0 {
        let start=seq![Cut::Receipt{qualified:true,bit:false}];
        let p=t.drop_last();
        joined_refusal_state(p,frozen);
        zero_sender_prefix(p,frozen);
        let changed=joined_refusal_status(t);
        assert(changed.drop_last() =~= joined_refusal_status(p));
        assert((start+t).drop_last() =~= start+p);
        assert((start+changed).drop_last() =~= start+joined_refusal_status(p));
    }
}

pub open spec fn publish_sidecar_slot(gate:Option<bool>,closing:bool,authorized:bool,
    frozen:Option<Seq<u8>>,dummy:Seq<u8>) -> Option<Seq<u8>> {
    if closing || gate.is_none() || gate.unwrap()!=authorized {None} else {
        let record=if gate.unwrap() {frozen} else {Some(dummy)};
        if record.is_some() && record.unwrap().len()==16 {record} else {None}
    }
}

// The helper receives one gate byte followed by all sixteen frozen bytes.
// Its low eight mask lanes are reused for both fixed-width loads.
pub open spec fn gated_byte(gate:u8, source:u8, dummy:u8) -> u8 {
    let mask:u8 = if gate==1 {255} else {0};
    (source & mask) | (dummy & !mask)
}

pub proof fn gated_byte_value(gate:u8, source:u8, dummy:u8)
    ensures gated_byte(gate,source,dummy)==if gate==1 {source} else {dummy},
{
    reveal(gated_byte);
    assert((source & 255u8) | (dummy & !255u8) == source) by(bit_vector);
    assert((source & 0u8) | (dummy & !0u8) == dummy) by(bit_vector);
}

pub proof fn gated_decoder_handoff(bit:bool,authorized:bool,closing:bool,
    gate:Option<bool>,frozen:Option<Seq<u8>>,source:Seq<u8>,dummy:Seq<u8>)
    requires source.len()==16, dummy.len()==16,
        frozen.is_some() ==> source==frozen.unwrap(),
    ensures ({
        let ok=gate==Some(bit) && !closing && bit==authorized && (!bit || frozen.is_some());
        let selected=Seq::new(16,|i:int| gated_byte(if bit {1} else {0},source[i],dummy[i]));
        &&& gate==Some(bit) ==> (if ok {Some(selected)} else {None})
            ==publish_sidecar_slot(gate,closing,authorized,frozen,dummy)
        &&& !bit ==> selected==dummy
        &&& bit ==> selected==source
    })
{
    let selected=Seq::new(16,|i:int| gated_byte(if bit {1} else {0},source[i],dummy[i]));
    let expected=if bit {source} else {dummy};
    assert forall|i:int| 0<=i<16 implies #[trigger] selected[i]==expected[i] by {
        gated_byte_value(if bit {1} else {0},source[i],dummy[i]);
    }
    assert(selected =~= expected);
}

// One fresh standby FIFO per epoch. An empty worker read leaves the
// 16-byte zero-initialized send buffer untouched.
pub open spec fn standby_retired() -> Seq<u8> { Seq::new(16,|_i:int| 0u8) }
pub open spec fn standby_record(frame:Seq<u8>) -> bool {
    frame.len()==16 && frame[0]==86 && frame[1]==51 && frame[2]==65 && frame[3]==49
}
pub open spec fn standby_send(body:Seq<u8>,scheduled:bool) -> Option<Seq<u8>> {
    if standby_record(body) {Some(body)}
    else if scheduled && body.len()==0 {Some(standby_retired())} else {None}
}
pub open spec fn standby_receive(frame:Seq<u8>,scheduled:bool) -> Option<Option<Seq<u8>>> {
    if standby_record(frame) {Some(Some(frame))}
    else if scheduled && frame==standby_retired() {Some(None)} else {None}
}
pub proof fn standby_handoff(body:Seq<u8>,scheduled:bool,dummy:Seq<u8>)
    requires dummy.len()==16,
    ensures ({
        let sent=standby_send(body,scheduled);
        &&& sent.is_some() == (standby_record(body) || (scheduled && body.len()==0))
        &&& sent.is_some() ==> ({
            let frame=sent.unwrap();
            let received=standby_receive(frame,scheduled);
            &&& frame.len()==16
            &&& received==Some(if body.len()==0 {None} else {Some(body)})
            &&& publish_sidecar_slot(Some(false),false,false,received.unwrap(),dummy)==Some(dummy)
            &&& publish_sidecar_slot(Some(true),false,true,received.unwrap(),dummy)==received.unwrap()
        })
        &&& standby_receive(standby_retired(),false).is_none()
    })
{
    assert(standby_retired()[0]==0u8);
}

// The consumer checks its confirmed receipt and forwarding before acquiring
// the slot. Once acquired it clears the slot even if the identity check fails.
pub open spec fn take_sidecar_slot(slot:Option<Seq<u8>>,matched:bool,forwarded:bool,closing:bool,
    published:bool,identity:bool) -> (Option<Seq<u8>>,Option<Seq<u8>>) {
    if !matched || !forwarded || closing {(slot,None)} else {
        (None,if published && identity {slot} else {None})
    }
}

// Object IDs distinguish equal but independently allocated byte strings.
pub open spec fn sidecar_identity_matches(positive:bool,record:nat,frozen:Option<nat>,dummy:nat) -> bool {
    (positive && Some(record)==frozen) || (!positive && record==dummy)
}

pub proof fn checked_sidecar_identity(positive:bool,record:nat,frozen:Option<nat>,dummy:nat,
    bytes:Seq<u8>,matched:bool,forwarded:bool,closing:bool,published:bool)
    ensures ({
        let identity=sidecar_identity_matches(positive,record,frozen,dummy);
        let (remaining,input)=take_sidecar_slot(Some(bytes),matched,forwarded,closing,published,identity);
        &&& identity==(Some(record)==(if positive {frozen} else {Some(dummy)}))
        &&& input.is_some() == (matched && forwarded && !closing && published && identity)
        &&& input.is_some() ==> input==Some(bytes) && remaining.is_none()
    })
{}

pub proof fn joined_sidecar_transfer(bit:bool,confirmed:bool,returned:bool,ready:Option<bool>,
    status:Option<int>,producer_closed:bool,matched:bool,forwarded:bool,consumer_closed:bool,
    published:bool,identity:bool,frozen:Option<Seq<u8>>,dummy:Seq<u8>)
    requires dummy.len()==16, frozen.is_some() ==> frozen.unwrap().len()==16,
    ensures ({
        let gated=confirmed;
        let ops=sender_exit_suffix(gated,ready,status);
        let cuts=seq![Cut::Receipt{qualified:true,bit}]+ops;
        let s=run(cuts,frozen);
        let authorized=bit && ready==Some(true) && status==Some(0int);
        let physical=if returned {publish_sidecar_slot(if confirmed {Some(bit)} else {None},
            producer_closed,authorized,frozen,dummy)} else {None};
        let (remaining,input)=take_sidecar_slot(physical,matched,forwarded,consumer_closed,published,identity);
        let live=returned && confirmed && !producer_closed;
        let consume=matched && forwarded && !consumer_closed && published && identity;
        &&& physical==(if !live {None} else if bit {step(s,Cut::PublishSlot,frozen).slot} else {Some(dummy)})
        &&& input==(if consume {physical} else {None})
        &&& input.is_some() ==> live && consume && input.unwrap().len()==16
        &&& input.is_some() && bit ==> s.phase is Authorized && input==frozen
        &&& !bit ==> input==(if live && consume {Some(dummy)} else {None})
        &&& input.is_some() ==> remaining.is_none() &&
            take_sidecar_slot(remaining,true,true,false,true,true).1.is_none()
    })
{
    uniform_sender_join(bit,confirmed,ready,status,frozen);
}

// The direct consumer chooses two references by the published bit. Python
// object identity on the private lane implies equality of immutable bytes.
pub open spec fn sidecar_input(positive:bool,zero_qualified:bool,published:bool,same_object:bool,
    slot:Option<Seq<u8>>,expected:Option<Seq<u8>>,dummy:Seq<u8>) -> Option<Seq<u8>>
{
    let record=if positive {slot} else {Some(dummy)};
    let binding=if positive {expected} else {Some(dummy)};
    if (positive || zero_qualified) && (!positive || (published && same_object))
        && record.is_some() && record==binding {record} else {None}
}

pub proof fn sidecar_selection(t:Seq<Cut>,frozen:Option<Seq<u8>>,positive:bool,
    zero_qualified:bool,published:bool,same_object:bool,dummy:Seq<u8>)
    requires run(t,frozen).phase is Announced,run(t,frozen).consumer_open,
    ensures ({
        let s=run(t,frozen);
        let record=sidecar_input(positive,zero_qualified,published,same_object,s.slot,frozen,dummy);
        &&& !positive ==> record==(if zero_qualified {Some(dummy)} else {None})
        &&& positive ==> record==(if published && same_object {step(s,Cut::TakeSlot,frozen).input} else {None})
        &&& positive && record.is_some() ==> record==frozen && t.contains(Cut::ChildStatus(0))
            && t.contains(Cut::Receipt {qualified:true,bit:true}) && t.contains(Cut::WaitReturned(true))
    })
{
    stopped(t,frozen);
}

// The locked ticket operation saves the available private record even on zero.
// A qualified positive notification must agree with the checked local bit.
pub proof fn private_snapshot_handoff(t:Seq<Cut>,cut:int,ticket:bool,available:Option<(int,Seq<u8>)>)
    requires t.contains(Cut::Receipt {qualified:true,bit:true}) ==>
        ticket && available.is_some() && available.unwrap().0 < cut,
    ensures ({
        let snapshot = match available {Some((_,record)) => Some(record), None => None};
        let allowed = owner::deliver(cut,available,ticket,true);
        &&& run(t,snapshot) == run(t,allowed)
        &&& allowed.is_none() ==> run(t,snapshot).slot.is_none()
            && run(t,snapshot).input.is_none() && run(t,snapshot).decoded.is_none()
    }),
    decreases t.len()
{
    let snapshot = match available {Some((_,record)) => Some(record), None => None};
    let allowed = owner::deliver(cut,available,ticket,true);
    if allowed != snapshot && t.len()>0 {
        let prefix=t.drop_last();
        assert(prefix.push(t.last()) =~= t);
        assert(!prefix.contains(Cut::Receipt {qualified:true,bit:true})) by {
            if prefix.contains(Cut::Receipt {qualified:true,bit:true}) {
                let i=choose|i:int| 0<=i<prefix.len() && prefix[i]==(Cut::Receipt {qualified:true,bit:true});
                assert(t[i]==(Cut::Receipt {qualified:true,bit:true}));
            }
        }
        private_snapshot_handoff(prefix,cut,ticket,available);
        stopped(prefix,snapshot);
    }
    stopped(t,allowed);
}

pub proof fn frozen_input(before:Seq<owner::Step>,q:int,ticket:bool,later:Seq<owner::Step>,t:Seq<Cut>)
    requires q>=0, owner::run(before).bit.is_none(),
    ensures ({
        let s=run(t,owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true));
        &&& s.takes<=1
        &&& s.input.is_some() ==> ticket && owner::run(before).registered.is_some()
            && s.input==Some(owner::run(before).registered.unwrap().1)
            && owner::valid_candidate(owner::run(before).registered.unwrap().0,s.input.unwrap())
            && t.contains(Cut::Receipt {qualified:true,bit:true}) && t.contains(Cut::GatePassed)
            && t.contains(Cut::WaitReturned(true)) && t.contains(Cut::ChildStatus(0))
        &&& !ticket ==> s.decoded.is_none() && s.slot.is_none()
    })
{
    owner::frozen_release(before,q,ticket,later,true);
    stopped(t,owner::joined_record(owner::run(before.push(owner::Step::Cutoff(q,ticket))+later),true));
}

// The source audit supplies the observer mapping: the enrolled receiver's
// addressed socket send is absent at each transition of this profile. Other
// syscalls, writer identities, exact times and recipient bytes stay in R.
pub open spec fn receiver_addressed_sends(t:Seq<Cut>) -> nat decreases t.len() {
    if t.len()==0 {0} else {receiver_addressed_sends(t.drop_last())}
}
pub proof fn no_receiver_send(t:Seq<Cut>)
    ensures receiver_addressed_sends(t)==0,
    decreases t.len()
{if t.len()>0 {no_receiver_send(t.drop_last());}}

pub proof fn projection<R>(g:R,c:R,t:Seq<Cut>,test:spec_fn(R,bool)->bool)
    ensures (test(g,false)!=test(c,receiver_addressed_sends(t)>0)) ==
        (test(g,false)!=test(c,false))
{no_receiver_send(t);}

// For this two-bit projection both arms have support (false,false) and
// (false,true). Their arbitrary stopped answer rates are g and c. The
// optimal residual advantage is exactly the absolute answer-rate difference.
pub type JointTest=spec_fn(bool,bool)->bool;
pub open spec fn answer_rate(p:real,test:JointTest) -> real {
    (if test(false,true) {p} else {0real}) + (if test(false,false) {1real-p} else {0real})
}
pub proof fn exact_answer_projection(g:real,c:real,test:JointTest)
    requires 0real<=g<=1real,0real<=c<=1real,
    ensures ({
        let d=if g>=c {g-c} else {c-g};
        let best:JointTest=if g>=c {|_w:bool,a:bool|a} else {|_w:bool,a:bool|!a};
        &&& -d<=answer_rate(g,test)-answer_rate(c,test)<=d
        &&& answer_rate(g,best)-answer_rate(c,best)==d
    })
{}

pub open spec fn authorized() -> Seq<Cut> {
    seq![Cut::Receipt {qualified:true,bit:true},Cut::GatePassed,Cut::WaitReturned(true),Cut::ChildStatus(0)]
}
pub proof fn handoff_witness(record:Seq<u8>,result:Option<Seq<u8>>)
    ensures ({
        let p=authorized().push(Cut::PublishSlot);
        let a=p.push(Cut::Announce);
        let k=a.push(Cut::TakeSlot);
        let d=k.push(Cut::DecodeReturned(result));
        &&& run(p,Some(record)).slot==Some(record) && run(p,Some(record)).takes==0
        &&& run(a,Some(record)).takes==0 && run(a,Some(record)).input.is_none()
        &&& run(k,Some(record)).slot.is_none() && run(k,Some(record)).input==Some(record)
        &&& run(k,Some(record)).decoded.is_none()
        &&& run(d,Some(record)).decoded==result && run(d,Some(record)).takes==1 && !run(d,Some(record)).consumer_open
        &&& receiver_addressed_sends(d)==0
    })
{
    reveal_with_fuel(run,12);
    no_receiver_send(authorized().push(Cut::PublishSlot).push(Cut::Announce).push(Cut::TakeSlot).push(Cut::DecodeReturned(result)));
}

// A rejection before publication and its finally announcement cannot be
// turned into delivery by a late successful wait, receipt, or reannouncement.
pub open spec fn rejected(s:State) -> bool {
    (s.phase is Failed || s.phase is Announced || s.phase is Closed)
        && s.slot.is_none() && s.input.is_none() && s.decoded.is_none()
}
pub proof fn rejected_suffix(p:Seq<Cut>,tail:Seq<Cut>,frozen:Option<Seq<u8>>)
    requires rejected(run(p,frozen)),
    ensures rejected(run(p+tail,frozen)) && run(p+tail,frozen).takes==0,
    decreases tail.len()
{
    if tail.len()==0 {assert(p+tail =~= p);} else {
        rejected_suffix(p,tail.drop_last(),frozen);
        assert((p+tail).drop_last() =~= p+tail.drop_last());
        assert((p+tail).last()==tail.last());
    }
    stopped(p+tail,frozen);
}

// Once detached, the input history remains the same frozen record, even if
// the decoder dies or a second consumer invocation is attempted.
pub proof fn taken_suffix(p:Seq<Cut>,tail:Seq<Cut>,frozen:Option<Seq<u8>>)
    requires run(p,frozen).input.is_some(),
    ensures run(p+tail,frozen).input==run(p,frozen).input
        && run(p+tail,frozen).slot.is_none() && run(p+tail,frozen).takes==1,
    decreases tail.len()
{
    stopped(p,frozen);
    if tail.len()==0 {assert(p+tail =~= p);} else {
        taken_suffix(p,tail.drop_last(),frozen);
        stopped(p+tail.drop_last(),frozen);
        assert((p+tail).drop_last() =~= p+tail.drop_last());
        assert((p+tail).last()==tail.last());
    }
    stopped(p+tail,frozen);
}

} // verus!
