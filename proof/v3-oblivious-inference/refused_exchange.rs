//! The opt-in client after authentication. Both roles complete the same framed
//! Noise I/O on semantic refusal; only the protected checkpoint keeps admission.
use crate::{checked_slot_reads as reads, isolated_qwen as qwen, preloaded_candidate as pre,
            readiness_checkpoint::{padded_response, qualifying}};
use confined_inference::{canonical_record as input, v3_wire as wire, v3_prompt};
use date_boundary::{client::{Established, PaddedAwaiting, ReadResult}, composition::Transport,
    effects::{self, Error, Hash, Io}, noise_nk::{Channel, Primitives}, packet_game};
use vstd::prelude::*;

verus! {

pub enum Role { Genuine, Cover(u8) }
pub open spec fn allowed(role: Role) -> bool {
    match role { Role::Genuine => true, Role::Cover(decision) => decision == 1 }
}

pub fn mask_request(body: &mut [u8; wire::REQUEST_BYTES], admitted: bool)
    ensures forall|j:int| 0 <= j < wire::REQUEST_BYTES ==> #[trigger] final(body)@[j] ==
        if admitted { old(body)@[j] } else { 0u8 },
{
    let mask = core::hint::black_box(0u8.wrapping_sub(admitted as u8));
    for byte in it: body.iter_mut()
        invariant
            mask == if admitted {255u8} else {0u8},
            forall|j:int| #![auto] 0 <= j < it.index() ==>
                *final(it.seq()[j]) == if admitted {*it.seq()[j]} else {0u8},
    {
        let ghost index = it.index();
        assert(*byte == *it.seq()[index]);
        assert((*byte & mask) == if admitted {*byte} else {0u8}) by(bit_vector)
            requires mask == if admitted {255u8} else {0u8};
        *byte &= mask;
        assert(*byte == if admitted {*it.seq()[index]} else {0u8});
    }
}

pub open spec fn payload(record:Seq<u8>, role:Role, body:Seq<u8>) -> bool {
    &&& body.len() == wire::REQUEST_BYTES
    &&& if allowed(role) && pre::admitted_input(record) {qwen::request_for(pre::user(record),body)}
        else {forall|j:int| 0 <= j < wire::REQUEST_BYTES ==> #[trigger] body[j] == 0u8}
}

pub fn prepare(record: &[u8;65], role: &Role, body: &mut [u8;wire::REQUEST_BYTES]) -> (admitted:bool)
    requires qwen::tables(),
    ensures admitted == (pre::admitted_input(record@) && allowed(*role)),
            payload(record@,*role,final(body)@),
{
    let encoded = input::prepare(record,body,&mut [0u8;136],&mut [0u32;v3_prompt::PREFILL_SLOTS]);
    proof {
        let text = input::canonical_user(record@);
        assert(vstd::utf8::valid_utf8(text) && text.len() <= 64);
        crate::prompt_admission::bounded_prompt(text);
        assert(encoded == pre::admitted_input(record@));
        if encoded { pre::admitted(record@,body@); }
    }
    let admitted = encoded & match role {Role::Genuine => true, Role::Cover(byte) => *byte == 1};
    let ghost before = body@;
    mask_request(body,admitted);
    proof { if admitted { assert(body@ =~= before); } }
    admitted
}

// This input point is after complete private preparation, public release and
// checkpoint setup. All protocol and short/failed-write outcomes are retained.
pub fn send<P:Primitives,I:Io>(session:Established<Channel<P>>,io:&mut I,id:&[u8;8],
    body:&[u8;wire::REQUEST_BYTES],original:&mut[u8],scratch:&mut[u8],frame:&mut[u8])
    -> (out:Result<PaddedAwaiting<P>,Error>)
    requires session.valid(),
    ensures final(io).received()==old(io).received(),
        !session.transport().failed() && !session.transport().send_used() ==>
            ((out != Err(Error::Protocol)) == (body.len()<=session.approval().max_request &&
                old(original).len()==session.approval().max_request+9 &&
                old(scratch).len()==session.approval().max_request+13 && old(frame).len()==session.approval().max_request+33)),
        match out {
        Err(Error::Protocol) => final(io).observed()==old(io).observed() && date_boundary::operations::zero(final(frame)@),
        _ => {
            let req=packet_game::request(id@,body@);
            let plain=date_boundary::operations::request_plain(req, session.approval().max_request);
            &&& final(frame)@==effects::frame(P::seal_model(session.transport().send_key(),0,Seq::empty(),plain))
            &&& final(frame).len()==session.approval().max_request+33
            &&& effects::extension(old(io).observed(),final(io).observed(),final(frame)@)
            &&& match out {
                Ok(next) => next.valid() && next.request_record()==req && next.request_id()==id@ &&
                    next.transport().receive_key()==session.transport().receive_key() &&
                    next.approval()==session.approval() && final(io).observed()==old(io).observed()+final(frame)@,
                Err(e)=>e==Error::Io,
            }
        },
    },
{
    session.send_framed_request(io,id,body,original,scratch,frame)
}

// 'candidate' records protected local eligibility, before the clock/lock
// cutoff. The protocol read result is kept even on a refused request.
pub struct Received {
    pub read:ReadResult,
    pub candidate:Option<[u8;wire::RESPONSE_BYTES]>,
    pub receipt:Ghost<Option<bool>>,
}

pub open spec fn eligible(admitted:bool, read:ReadResult, dest:Seq<u8>) -> bool {
    match read {
        ReadResult::Delivered(status,n) => admitted && status==0 && qualifying(padded_response::body(dest,n)),
        _=>false,
    }
}

pub fn receive<P:Primitives,I:Io,D:Hash>(awaiting:PaddedAwaiting<P>,io:&mut I,admitted:bool,
    wire_in:&mut[u8],scratch:&mut[u8],dest:&mut[u8])->(out:Received)
    requires awaiting.valid(),
    ensures
        out.candidate.is_some()==eligible(admitted,out.read,final(dest)@),
        (out.read is Delivered)==(out.receipt@==Some(true)),
        out.receipt@.is_none() ==> final(io).observed()==old(io).observed(),
        out.receipt@.is_some()==(old(wire_in).len()==awaiting.approval().max_response+34 &&
            final(io).received().len()==old(io).received().len()+old(wire_in).len() &&
            !awaiting.transport().failed() && !awaiting.transport().receive_used() &&
            date_boundary::operations::open_ready(awaiting.response_kind(),awaiting.approval().max_response,
                                                 final(wire_in)@,old(scratch)@.len(),old(dest)@.len()) &&
            date_boundary::operations::acceptable::<P>(awaiting.response_kind(),awaiting.approval().max_response,
                                                       awaiting.transport().receive_key(),final(wire_in)@)),
        out.candidate matches Some(record) ==> out.read matches ReadResult::Delivered(0,n)
            && record@==padded_response::body(final(dest)@,n),
        (out.read is WrongCapacity)==(old(wire_in).len()!=awaiting.approval().max_response+34),
        out.read is WrongCapacity ==> final(io).received()==old(io).received(),
        out.read is Stopped ==> exists|n:int| 0<=n<final(wire_in).len() &&
            final(io).received()==old(io).received()+final(wire_in)@.take(n),
        out.read is WrongCapacity || out.read is Stopped ==> final(io).observed()==old(io).observed(),
        !(out.read is WrongCapacity || out.read is Stopped) ==> {
            &&& final(io).received()==old(io).received()+final(wire_in)@
            &&& effects::extension(old(io).observed(),final(io).observed(),effects::frame(D::digest(final(wire_in)@.skip(4))@))
        },
        !(out.read is Delivered) ==> date_boundary::operations::zero(final(dest)@),
        out.read matches ReadResult::Delivered(status,n) ==> {
            let c=final(wire_in)@.skip(4);
            let p=P::open_model(awaiting.transport().receive_key(),0,Seq::empty(),c);
            &&& p matches Some(plain) && plain.subrange(4,4+n as int)==final(dest)@.take(n as int)
            &&& status==final(dest)@[9]
            &&& date_boundary::records::response_valid(final(dest)@.take(n as int),awaiting.request_id(),
                                                      awaiting.approval().max_response as usize)
            &&& final(io).observed()==old(io).observed()+effects::frame(D::digest(c)@)
        },
{
    let mut attempt=Ghost(None);
    let read=awaiting.read_and_deliver::<I,D>(io,wire_in,scratch,dest,&mut attempt);
    let mut candidate=None;
    if let ReadResult::Delivered(status, n)=read {
        let (bytes,valid)=padded_response::copy_and_qualify(dest,n,status);
        if valid & admitted { candidate=Some(bytes); }
    }
    Received{read,candidate,receipt:attempt}
}

}

verus! {

pub enum Progress { Pending, Failed, Done }
pub enum Path { Before(Progress), SendFailed(Error), OwnerNotice(Progress), Read(Received) }
pub struct Exchange { pub path:Path, pub admitted:bool, pub body:Ghost<Seq<u8>> }

// Entry covers private record/owner acquisition, the public wait and successful
// creation of the worker. Only the Done arm reaches the authenticated socket.
pub fn exchange<P:Primitives,I:Io,D:Hash>(entry:Progress,notice:Progress,role:&Role,record:&[u8;65],
    session:Established<Channel<P>>,io:&mut I,id:&[u8;8],original:&mut[u8],sending:&mut[u8],
    outbound:&mut[u8],inbound:&mut[u8],opening:&mut[u8],dest:&mut[u8])->(out:Exchange)
    requires session.valid(), qwen::tables(),
    ensures
        (out.path is Before)==!(entry is Done),
        out.path matches Path::Before(p) ==> p==entry && final(io).observed()==old(io).observed()
            && final(io).received()==old(io).received(),
        entry is Done ==> ({
            let req=packet_game::request(id@,out.body@);
            let frame=effects::frame(P::seal_model(session.transport().send_key(),0,Seq::empty(),
                date_boundary::operations::request_plain(req,session.approval().max_request)));
            &&& out.admitted==(pre::admitted_input(record@) && allowed(*role))
            &&& payload(record@,*role,out.body@)
            &&& out.path matches Path::SendFailed(e) ==> {
                &&& final(io).received()==old(io).received()
                &&& if e==Error::Protocol {final(io).observed()==old(io).observed() && date_boundary::operations::zero(final(outbound)@)}
                    else {e==Error::Io && final(outbound)@==frame &&
                          effects::extension(old(io).observed(),final(io).observed(),frame)}
            }
            &&& !session.transport().failed() && !session.transport().send_used() &&
                wire::REQUEST_BYTES<=session.approval().max_request &&
                old(original).len()==session.approval().max_request+9 &&
                old(sending).len()==session.approval().max_request+13 &&
                old(outbound).len()==session.approval().max_request+33 ==>
                    !(out.path matches Path::SendFailed(Error::Protocol))
            &&& out.path matches Path::OwnerNotice(p) ==> role is Cover && p==notice && !(p is Done) &&
                final(io).received()==old(io).received() && final(io).observed()==old(io).observed()+frame
                && final(outbound)@==frame
            &&& out.path matches Path::Read(r) ==> {
                let sent=old(io).observed()+frame;
                let cipher=final(inbound)@.skip(4);
                &&& role is Genuine || notice is Done
                &&& final(outbound)@==frame && sent.is_prefix_of(final(io).observed())
                &&& r.candidate.is_some()==eligible(out.admitted,r.read,final(dest)@)
                &&& (r.read is Delivered)==(r.receipt@==Some(true))
                &&& r.receipt@.is_none() ==> final(io).observed()==sent
                &&& (r.read is WrongCapacity)==(old(inbound).len()!=session.approval().max_response+34)
                &&& r.read is WrongCapacity ==> final(io).received()==old(io).received()
                &&& r.read is WrongCapacity || r.read is Stopped ==> final(io).observed()==sent
                &&& r.read is Stopped ==> exists|n:int| 0<=n<final(inbound).len() &&
                    final(io).received()==old(io).received()+final(inbound)@.take(n)
                &&& !(r.read is WrongCapacity || r.read is Stopped) ==>
                    final(io).received()==old(io).received()+final(inbound)@ &&
                    effects::extension(sent,final(io).observed(),effects::frame(D::digest(cipher)@))
                &&& r.read matches ReadResult::Delivered(status,n) ==> {
                    let p=P::open_model(session.transport().receive_key(),0,Seq::empty(),cipher);
                    &&& p matches Some(plain) && plain.subrange(4,4+n as int)==final(dest)@.take(n as int)
                    &&& date_boundary::records::response_valid(final(dest)@.take(n as int),id@,
                                                                session.approval().max_response as usize)
                    &&& status==final(dest)@[9]
                    &&& final(io).observed()==sent+effects::frame(D::digest(cipher)@)
                }
                &&& r.candidate matches Some(bytes) ==> r.read matches ReadResult::Delivered(0,n)
                    && bytes@==padded_response::body(final(dest)@,n)
            }
        }),
{
    match entry {
        Progress::Done=>{},
        _=>return Exchange{path:Path::Before(entry),admitted:false,body:Ghost(Seq::empty())},
    }
    let mut body=[0u8;wire::REQUEST_BYTES];
    let admitted=prepare(record,role,&mut body);
    let awaiting=match send(session,io,id,&body,original,sending,outbound) {
        Err(e)=>return Exchange{path:Path::SendFailed(e),admitted,body:Ghost(body@)},
        Ok(next)=>next,
    };
    if let Role::Cover(_)=role {
        match notice {
            Progress::Done=>{},
            _=>return Exchange{path:Path::OwnerNotice(notice),admitted,body:Ghost(body@)},
        }
    }
    let ghost sent=io.observed();
    let r=receive::<P,I,D>(awaiting,io,admitted,inbound,opening,dest);
    proof {
        if !(r.read is WrongCapacity || r.read is Stopped) {
            let receipt=effects::frame(D::digest(inbound@.skip(4))@);
            let k=choose|k:int| 0<=k<=receipt.len() && io.observed()==sent+receipt.take(k);
            assert((sent+receipt.take(k)).take(sent.len() as int) =~= sent);
        }
    }
    Exchange{path:Path::Read(r),admitted,body:Ghost(body@)}
}

// The same evaluator used by the service produces a canonical padded error
// even when the dummy is valid as an outer authenticated transport record.
// This error qualifies as a response record, so admission must still gate it.
pub fn evaluate_dummy<F:FnMut()->bool>(request:&[u8;wire::REQUEST_BYTES],
    decoder:&mut confined_inference::decoder::Decoder,logits:&mut[f32],
    response:&mut[u8;wire::RESPONSE_BYTES],cancelled:&mut F)->(stopped:bool)
    requires confined_inference::native_float::native_model(),old(decoder).valid(),
        old(decoder).limit()>=v3_prompt::PREFILL_SLOTS+2,
        old(logits).len()==confined_inference::qwen3::VOCAB,forall|f:F| f.requires(()),
        forall|i:int| 0<=i<wire::REQUEST_BYTES ==> #[trigger] request@[i]==0u8,
    ensures wire::genuine(old(decoder).model_weights(),request@,final(response)@,stopped),
        wire::word_at(final(response)@,0)==wire::ANSWER && wire::zero_reply(final(response)@),
        qualifying(final(response)@),
{
    proof {
        let (a,b,c,d)=(request@[0],request@[1],request@[2],request@[3]);
        assert((((a as u32)<<24)|((b as u32)<<16)|((c as u32)<<8)|(d as u32))==0u32)
            by(bit_vector) requires a==0,b==0,c==0,d==0;
    }
    wire::evaluate(decoder,logits,request,response,cancelled)
}

// The slot can contain a successfully received but ineligible Response.
// Keep that occupation distinct from a worker or clock failure. 'published'
// is the successful store tick if the publisher acquired the lock first.
// A stop or error before latch produces no new latch value. A later join
// failure can suppress a returned record even after a positive latch.
pub enum Ticket { Pending, Failed, Byte(u8) }
pub enum Latch { Pending, Failed, Value(bool) }
pub struct Cut { pub occupied:bool, pub local:bool, pub latch:Latch, pub private:Option<Seq<u8>> }

pub open spec fn checkpoint(role:Role, out:Exchange, published:Option<u64>, deadline:u64,
    sample:Progress,ticket:Ticket,joined:bool,owner_record:Option<Seq<u8>>) -> Cut {
    let received=match out.path { Path::Read(r)=>r.read is Delivered,_=>false };
    let record=match out.path { Path::Read(r)=>r.candidate,_=>None };
    let occupied=received && published.is_some() && sample is Done;
    let local=occupied && record.is_some() && published.unwrap()<deadline;
    let latch=if let Path::Before(p)=out.path {
        if p is Failed {Latch::Failed} else {Latch::Pending}
    } else {match sample {
        Progress::Pending=>Latch::Pending,Progress::Failed=>Latch::Failed,
        Progress::Done=>match role {
            Role::Genuine=>Latch::Value(local),
            Role::Cover(_)=>match ticket {
                Ticket::Pending=>Latch::Pending,Ticket::Failed=>Latch::Failed,
                Ticket::Byte(v)=>if v>(if local {1u8} else {0u8}) {Latch::Failed} else {Latch::Value(v==1)},
            },
        },
    }};
    let private=if latch==Latch::Value(true) && joined {
        match role {Role::Genuine=>Some(record.unwrap()@),Role::Cover(_)=>owner_record}
    } else {None};
    Cut{occupied,local,latch,private}
}

// Arbitrary clock ordering, ticket byte, worker/join outcome and adaptive
// consuming-read ticks. Host-visible events remain in the read transcript.
pub proof fn stopped<H>(role:Role,out:Exchange,dest:Seq<u8>,published:Option<u64>,deadline:u64,
    sample:Progress,ticket:Ticket,joined:bool,owner_record:Option<Seq<u8>>,ticks:Seq<reads::Tick<H>>)
    requires out.path matches Path::Read(r) ==> r.candidate.is_some()==eligible(out.admitted,r.read,dest),
    ensures ({
        let cut=checkpoint(role,out,published,deadline,sample,ticket,joined,owner_record);
        let trace=reads::run(ticks,cut.private);
        &&& reads::public_rows(trace.history)==reads::public_events(ticks)
        &&& !out.admitted || !(out.path is Read) || !(published matches Some(t) && t<deadline) ==>
            !cut.local && cut.latch!=Latch::Value(true) && cut.private.is_none() && trace.seen.len()==0
        &&& cut.latch==Latch::Value(true) ==> cut.local && cut.occupied &&
            (out.path matches Path::Read(r) && r.candidate.is_some())
        &&& sample is Done && (published matches Some(t) && t<deadline) &&
            (out.path matches Path::Read(r) && eligible(out.admitted,r.read,dest)) ==> {
                let r=match out.path { Path::Read(value)=>Some(value), _=>None }.unwrap();
                &&& cut.local && cut.occupied
                &&& role is Genuine ==> cut.latch==Latch::Value(true) &&
                    (joined ==> cut.private==Some(r.candidate.unwrap()@))
                &&& role is Cover ==> match ticket {
                    Ticket::Pending=>cut.latch==Latch::Pending, Ticket::Failed=>cut.latch==Latch::Failed,
                    Ticket::Byte(0)=>cut.latch==Latch::Value(false) && cut.private.is_none(),
                    Ticket::Byte(1)=>cut.latch==Latch::Value(true) && (joined ==> cut.private==owner_record),
                    _=>cut.latch==Latch::Failed && cut.private.is_none(),
                }
            }
        &&& !joined ==> cut.private.is_none() && trace.seen.len()==0
        &&& trace.seen.len()>0 ==> cut.latch==Latch::Value(true) && out.admitted && joined &&
            trace.seen.is_prefix_of(reads::body(cut.private))
    }),
{
    let cut=checkpoint(role,out,published,deadline,sample,ticket,joined,owner_record);
    reads::stopped_reads(ticks,cut.private);
}

}

verus! {

// Compose actual socket I/O with every finite host/recipient read history.
// The owner only supplies its own record on the cover private port.
pub fn exchange_at_stop<P:Primitives,I:Io,D:Hash,H>(entry:Progress,notice:Progress,
    role:&Role,record:&[u8;65],session:Established<Channel<P>>,io:&mut I,id:&[u8;8],
    original:&mut[u8],sending:&mut[u8],outbound:&mut[u8],inbound:&mut[u8],opening:&mut[u8],dest:&mut[u8],
    Ghost(publication):Ghost<Option<u64>>,Ghost(deadline):Ghost<u64>,Ghost(sample):Ghost<Progress>,
    Ghost(ticket):Ghost<Ticket>,Ghost(joined):Ghost<bool>,Ghost(owner):Ghost<Option<Seq<u8>>>,
    Ghost(ticks):Ghost<Seq<reads::Tick<H>>>,Ghost(actions):Ghost<Seq<DispatcherAction>>)->(out:Exchange)
    requires session.valid(),qwen::tables(),
    ensures ({
        let cut=checkpoint(*role,out,publication,deadline,sample,ticket,joined,owner);
        let trace=reads::run(ticks,cut.private);
        &&& entry is Done ==> payload(record@,*role,out.body@)
        &&& reads::public_rows(trace.history)==reads::public_events(ticks)
        &&& !pre::admitted_input(record@) || !allowed(*role) || !(entry is Done) ==>
            !cut.local && cut.latch!=Latch::Value(true) && cut.private.is_none() && trace.seen.len()==0 &&
            atomic::instruction(atomic::byte(dispatch_events(cut.latch,actions)),atomic::Event::Probe).1
                != atomic::Result::Sample(Some(1))
        &&& trace.seen.len()>0 ==> out.admitted && cut.latch==Latch::Value(true) && joined &&
            (publication matches Some(t) && t<deadline) && trace.seen.is_prefix_of(reads::body(cut.private))
        &&& out.path matches Path::Read(r) ==> {
            let req=packet_game::request(id@,out.body@);
            let frame=effects::frame(P::seal_model(session.transport().send_key(),0,Seq::empty(),
                date_boundary::operations::request_plain(req,session.approval().max_request)));
            let sent=old(io).observed()+frame;
            &&& final(outbound)@==frame && sent.is_prefix_of(final(io).observed())
            &&& r.read matches ReadResult::Delivered(status,n) ==> {
                let c=final(inbound)@.skip(4);
                let opened=P::open_model(session.transport().receive_key(),0,Seq::empty(),c);
                &&& opened matches Some(p) && p.subrange(4,4+n as int)==final(dest)@.take(n as int)
                &&& final(io).observed()==sent+effects::frame(D::digest(c)@)
                &&& status==final(dest)@[9]
            }
        }
    }),
{
    let out=exchange::<P,I,D>(entry,notice,role,record,session,io,id,original,sending,outbound,inbound,opening,dest);
    proof {
        stopped(*role,out,dest@,publication,deadline,sample,ticket,joined,owner,ticks);
        let cut=checkpoint(*role,out,publication,deadline,sample,ticket,joined,owner);
        public_opportunities(cut.latch,actions);
    }
    out
}

}

verus! {
use crate::atomic_publication as atomic;

// The epoch has one publisher. A stop, dispatcher probe or missed atomic
// publication is allowed at any step. No unrelated socket traffic is used.
pub proof fn dispatcher_probe(h:Seq<atomic::Event>, latch:Latch)
    requires forall|i:int| 0<=i<h.len() && #[trigger] h[i]==atomic::Event::Publish(1) ==>
            latch==Latch::Value(true),
    ensures latch!=Latch::Value(true) ==> atomic::byte(h)!=1 &&
            atomic::instruction(atomic::byte(h),atomic::Event::Probe).1!=atomic::Result::Sample(Some(1)),
    decreases h.len(),
{
    if h.len()>0 {
        assert forall|i:int| 0<=i<h.drop_last().len() implies #[trigger] h.drop_last()[i]==h[i] by {}
        dispatcher_probe(h.drop_last(),latch);
        assert(h.last()==h[h.len()-1]);
    }
}
pub enum DispatcherAction { Publish, Probe, Other }
pub open spec fn dispatch_events(latch:Latch,actions:Seq<DispatcherAction>)->Seq<atomic::Event> {
    Seq::new(actions.len(), |i:int| match actions[i] {
        DispatcherAction::Publish=>match latch {
            Latch::Value(v)=>atomic::Event::Publish(if v {1u8} else {0u8}),
            _=>atomic::Event::Other,
        },
        DispatcherAction::Probe=>atomic::Event::Probe,
        DispatcherAction::Other=>atomic::Event::Other,
    })
}

pub proof fn public_opportunities(latch:Latch,actions:Seq<DispatcherAction>)
    ensures latch!=Latch::Value(true) ==>
        atomic::instruction(atomic::byte(dispatch_events(latch,actions)),atomic::Event::Probe).1
            != atomic::Result::Sample(Some(1)),
{
    let events=dispatch_events(latch,actions);
    dispatcher_probe(events,latch);
}

}

verus! {
// The private descriptor and authenticated transport are separate streams.
pub fn read_input<S:date_boundary::stream::Raw>(stdin:&mut S,record:&mut [u8;65])->(complete:bool)
    ensures final(stdin).observed()==old(stdin).observed(),
        ({
            let initial=old(stdin).received();let received=final(stdin).received();
            let part=received.skip(initial.len() as int);
            &&& received==initial+part && part.len()<=65
            &&& complete==(part.len()==65)
            &&& part==final(record)@.take(part.len() as int)
            &&& complete ==> part==final(record)@
        }),
{
    let ghost initial=stdin.received();
    let complete=date_boundary::stream::read_exact(stdin,record);
    proof {
        let n=choose|n:int| 0<=n<=record@.len() && (complete <==> n==record@.len()) &&
            stdin.received()==initial+record@.take(n);
        assert(stdin.received().skip(initial.len() as int) =~= record@.take(n));
        if complete {assert(record@.take(n) =~= record@);}
    }
    complete
}

// Other entry obligations include public release and worker creation. A
// private read failure can never send a dummy request as a semantic refusal.
pub fn genuine_read_exchange<P:Primitives,S:date_boundary::stream::Raw,I:Io,D:Hash>(
    stdin:&mut S,entry:Progress,session:Established<Channel<P>>,io:&mut I,id:&[u8;8],
    original:&mut[u8],sending:&mut[u8],outbound:&mut[u8],inbound:&mut[u8],opening:&mut[u8],
    dest:&mut[u8])->(out:Exchange)
    requires session.valid(),qwen::tables(),
    ensures final(stdin).observed()==old(stdin).observed(),
        ({
            let start=old(stdin).received();
            let record=final(stdin).received().skip(start.len() as int);
            let entered=record.len()==65 && entry is Done;
            let frame=effects::frame(P::seal_model(session.transport().send_key(),0,Seq::empty(),
                date_boundary::operations::request_plain(packet_game::request(id@,out.body@),session.approval().max_request)));
            &&& final(stdin).received()==start+record && record.len()<=65
            &&& (out.path is Before)==!entered
            &&& !entered ==> final(io).observed()==old(io).observed() && final(io).received()==old(io).received()
            &&& entered ==> out.admitted==pre::admitted_input(record) && payload(record,Role::Genuine,out.body@)
            &&& !(out.path is OwnerNotice)
            &&& out.path matches Path::SendFailed(e) ==> final(io).received()==old(io).received() &&
                (if e==Error::Protocol {final(io).observed()==old(io).observed()} else {
                    e==Error::Io && final(outbound)@==frame && effects::extension(old(io).observed(),final(io).observed(),frame)})
            &&& out.path matches Path::Read(r) ==> {
                let sent=old(io).observed()+frame;
                &&& final(outbound)@==frame && sent.is_prefix_of(final(io).observed())
                &&& r.candidate.is_some()==eligible(out.admitted,r.read,final(dest)@)
                &&& !out.admitted ==> r.candidate.is_none()
                &&& r.receipt@.is_none() ==> final(io).observed()==sent
                &&& r.read is Delivered ==> final(io).observed()==sent+effects::frame(D::digest(final(inbound)@.skip(4))@)
            }
        }),
{
    let mut record=[0u8;65];
    let complete=read_input(stdin,&mut record);
    let access=match entry {Progress::Done if !complete=>Progress::Failed,other=>other};
    exchange::<P,I,D>(access,Progress::Done,&Role::Genuine,&record,session,io,id,original,sending,outbound,inbound,opening,dest)
}

pub proof fn genuine_prompt_payload(prompt:Seq<u8>,received:Seq<u8>,admitted:bool,body:Seq<u8>)
    requires received==crate::public_notification_path::input_record(prompt),
        admitted==pre::admitted_input(received),payload(received,Role::Genuine,body),
    ensures admitted==(prompt.len()<=64 && vstd::utf8::valid_utf8(prompt)),
        admitted ==> qwen::request_for(prompt,body),
        !admitted ==> body.len()==wire::REQUEST_BYTES &&
            forall|i:int| 0<=i<body.len() ==> #[trigger] body[i]==0u8,
{
    crate::public_notification_path::preload_input(prompt,65,65);
}
}

verus! {
// The cover first reads its public dummy record, sends P, encodes the
// record, then reads the owner's private admission decision on the same fd.
// Only a completed acquisition reaches the later request mask.
pub fn cover_input<S:date_boundary::stream::Raw>(owner:&mut S,body:&mut[u8;wire::REQUEST_BYTES])
    ->(result:Option<bool>)
    requires qwen::tables(),
    ensures ({
        let before=old(owner).received();
        let input=final(owner).received().skip(before.len() as int);
        let written=final(owner).observed().skip(old(owner).observed().len() as int);
        &&& final(owner).received()==before+input && input.len()<=66
        &&& final(owner).observed()==old(owner).observed()+written
        &&& written.is_prefix_of(seq![80u8])
        &&& input.len()<65 ==> written.len()==0 && final(body)@==old(body)@
        &&& result.is_some()==(input.len()==66)
        &&& input.len()==66 ==> written==seq![80u8]
        &&& result matches Some(admitted) ==> ({
            let record=input.take(65);let role=Role::Cover(input[65]);
            &&& admitted==(pre::admitted_input(record) && allowed(role))
            &&& payload(record,role,final(body)@)
        })
    }),
{
    let ghost before=owner.received();
    let ghost initial=owner.observed();
    let mut record=[0u8;65];
    if !read_input(owner,&mut record) {return None;}
    let cue=[80u8];
    proof {assert(cue@ =~= seq![80u8]);}
    if !date_boundary::stream::write_all(owner,&cue) {
        proof {
            let n=choose|n:int| 0<=n<=1 && owner.observed()==initial+seq![80u8].take(n);
            assert(owner.observed().skip(initial.len() as int) =~= seq![80u8].take(n));
        }
        return None;
    }
    let encoded=input::prepare(&record,body,&mut [0u8;136],&mut [0u32;v3_prompt::PREFILL_SLOTS]);
    proof {
        let text=input::canonical_user(record@);
        assert(vstd::utf8::valid_utf8(text) && text.len()<=64);
        crate::prompt_admission::bounded_prompt(text);
        assert(encoded==pre::admitted_input(record@));
        if encoded {pre::admitted(record@,body@);}
    }
    let ghost prefix=owner.received();
    let mut decision=[0u8;1];
    let full=date_boundary::stream::read_exact(owner,&mut decision);
    proof {
        let n=choose|n:int| 0<=n<=decision@.len() && (full <==> n==decision@.len()) &&
            owner.received()==prefix+decision@.take(n);
        assert(owner.received().skip(before.len() as int) =~= record@+decision@.take(n));
        assert(owner.observed().skip(initial.len() as int) =~= seq![80u8]);
        assert(owner.received().skip(before.len() as int).take(65) =~= record@);
    }
    if !full {return None;}
    let admitted=encoded & (decision[0]==1);
    let ghost raw=body@;
    mask_request(body,admitted);
    proof {if admitted {assert(body@ =~= raw);}}
    Some(admitted)
}
}

verus! {
// Mirrors the owner's two fixed-width comparisons on encoder stdout.
pub open spec fn owner_decision(body:Seq<u8>) -> Option<u8> {
    if body.len()!=wire::REQUEST_BYTES { None }
    else if body.take(4)==seq![0x56u8,0x33,0x51,0x31] { Some(1) }
    else if forall|i:int| 0<=i<body.len() ==> #[trigger] body[i]==0u8 { Some(0) }
    else { None }
}

pub proof fn encoded_owner_decision(private:Seq<u8>,body:Seq<u8>)
    requires qwen::tables(), private.len()==65, input::encoded(body,input::input_model(private)),
    ensures owner_decision(body)==Some(if pre::admitted_input(private) {1u8} else {0u8}),
{
    if pre::admitted_input(private) {
        crate::prompt_admission::bounded_prompt(pre::user(private));
        let (a,b,c,d)=(body[0],body[1],body[2],body[3]);
        assert(a==0x56 && b==0x33 && c==0x51 && d==0x31) by(bit_vector)
            requires (((a as u32)<<24)|((b as u32)<<16)|((c as u32)<<8)|(d as u32))==0x56335131u32;
        assert(body.take(4) =~= seq![0x56u8,0x33,0x51,0x31]);
    } else {
        assert(body[0]==0u8);
        assert(body.take(4)[0]==0u8);
    }
}

// A complete-record decision from the small helper replaces the pinned
// tokenizer's success/refusal classification without materializing its frame.
pub fn owner_admission_bit(private:&[u8;65],Ghost(encoded):Ghost<Seq<u8>>)->(bit:u8)
    requires qwen::tables(),
    ensures bit==(if pre::admitted_input(private@) {1u8} else {0u8}),
        input::encoded(encoded,input::input_model(private@)) ==> owner_decision(encoded)==Some(bit),
{
    let admitted=crate::owner_admission::admitted(private);
    proof {
        if input::encoded(encoded,input::input_model(private@)) {encoded_owner_decision(private@,encoded);}
    }
    admitted as u8
}

// The owner receives the fixed encoder reply into a buffer with one spare
// byte. Only the returned prefix is initialized by the pipe. An EOF with
// exactly REQUEST_BYTES and a successful child exit are both required.
pub open spec fn buffered_owner_decision(storage:Seq<u8>,used:nat,eof:bool,success:bool)->Option<u8> {
    if storage.len()!=wire::REQUEST_BYTES+1 || used!=wire::REQUEST_BYTES || !eof || !success {None}
    else {owner_decision(storage.take(used as int))}
}

pub proof fn encoder_reply_prefix(storage:Seq<u8>,stream:Seq<u8>,used:nat,eof:bool,success:bool,
    private:Seq<u8>)
    requires storage.len()==wire::REQUEST_BYTES+1, used<=storage.len(), used<=stream.len(),
        storage.take(used as int)==stream.take(used as int), eof ==> used==stream.len(),
    ensures ({
        let result=buffered_owner_decision(storage,used,eof,success);
        &&& result==(if eof && success {owner_decision(stream)} else {None})
        &&& result.is_some() ==> eof && success && used==wire::REQUEST_BYTES
        &&& eof && success && qwen::tables() && private.len()==65 &&
            input::encoded(stream,input::input_model(private)) ==>
                result==Some(if pre::admitted_input(private) {1u8} else {0u8})
    })
{
    if eof {
        assert(stream.take(used as int) =~= stream);
        if success && qwen::tables() && private.len()==65 && input::encoded(stream,input::input_model(private)) {
            encoded_owner_decision(private,stream);
        }
    }
}

// The owner stream carries plaintext only inside the trusted handoff. The
// application transport receives only the result of the ordinary request send.
pub fn cover_input_send<P:Primitives,S:date_boundary::stream::Raw,I:Io>(
    owner:&mut S,release:Progress,session:Established<Channel<P>>,io:&mut I,id:&[u8;8],
    body:&mut[u8;wire::REQUEST_BYTES],original:&mut[u8],scratch:&mut[u8],outbound:&mut[u8])
    ->(out:Option<(bool,Result<PaddedAwaiting<P>,Error>)>)
    requires qwen::tables(),session.valid(),
    ensures final(io).received()==old(io).received(),
        ({
            let input=final(owner).received().skip(old(owner).received().len() as int);
            let request=packet_game::request(id@,final(body)@);
            let frame=effects::frame(P::seal_model(session.transport().send_key(),0,Seq::empty(),
                date_boundary::operations::request_plain(request,session.approval().max_request)));
            &&& out.is_some()==(input.len()==66 && release is Done)
            &&& out.is_none() ==> final(io).observed()==old(io).observed()
            &&& out matches Some((admitted,result)) ==> {
                let record=input.take(65);let role=Role::Cover(input[65]);
                &&& admitted==(pre::admitted_input(record) && allowed(role))
                &&& payload(record,role,final(body)@)
                &&& final(owner).observed()==old(owner).observed()+seq![80u8]
                &&& match result {
                    Err(Error::Protocol)=>final(io).observed()==old(io).observed(),
                    Err(e)=>e==Error::Io && final(outbound)@==frame &&
                        effects::extension(old(io).observed(),final(io).observed(),frame),
                    Ok(next)=>next.valid() && next.request_record()==request &&
                        final(outbound)@==frame && final(io).observed()==old(io).observed()+frame,
                }
            }
        }),
{
    let admission=cover_input(owner,body);
    if let (Some(admitted),Progress::Done)=(admission,release) {
        Some((admitted,send(session,io,id,body,original,scratch,outbound)))
    } else {None}
}

pub open spec fn hello_record(cover:Seq<u8>) -> bool {
    cover.len()==65 && cover.take(6)==seq![5u8,104,101,108,108,111]
}

pub proof fn hello_admitted(cover:Seq<u8>)
    requires hello_record(cover),
    ensures pre::admitted_input(cover),
{
    assert(cover[0]==cover.take(6)[0]);
    let hello=seq![104u8,101,108,108,111];
    assert(pre::user(cover) =~= hello) by {
        assert forall|i:int| 0<=i<5 implies #[trigger] pre::user(cover)[i]==hello[i] by {
            assert(cover.take(6)[1+i]==cover[1+i]);
        }
    }
    assert(vstd::utf8::valid_utf8(seq![104u8,101,108,108,111])) by(compute);
}

// The private file and the cover client's public preload can be different
// records. Bind them only through the checked encoder decision on the socket.
pub fn cover_owner_send<P:Primitives,S:date_boundary::stream::Raw,I:Io>(
    owner:&mut S,release:Progress,session:Established<Channel<P>>,io:&mut I,id:&[u8;8],
    body:&mut[u8;wire::REQUEST_BYTES],original:&mut[u8],scratch:&mut[u8],outbound:&mut[u8],
    Ghost(private):Ghost<Seq<u8>>,Ghost(encoded):Ghost<Seq<u8>>,
    Ghost(preload):Ghost<Seq<u8>>,Ghost(later):Ghost<Seq<u8>>)
    ->(out:Option<(bool,Result<PaddedAwaiting<P>,Error>)>)
    requires qwen::tables(),session.valid(),preload.len()==65,private.len()==65,
    ensures ({
        let input=final(owner).received().skip(old(owner).received().len() as int);
        &&& out.is_some()==(input.len()==66 && release is Done)
        &&& final(io).received()==old(io).received()
        &&& out.is_some() ==> final(owner).observed()==old(owner).observed()+seq![80u8]
        &&& out.is_none() ==> final(io).observed()==old(io).observed()
        &&& out matches Some((admitted,result)) ==> {
            let transcript=preload.push(owner_decision(encoded).unwrap_or(0u8))+later;
            &&& input::encoded(encoded,input::input_model(private)) && input.is_prefix_of(transcript) && (hello_record(preload) || pre::admitted_input(preload)) ==> {
                &&& admitted==pre::admitted_input(private)
                &&& payload(preload,Role::Cover(if pre::admitted_input(private) {1} else {0}),final(body)@)
            }
            &&& result matches Ok(next) ==> next.valid()
                && next.request_record()==packet_game::request(id@,final(body)@)
                && final(io).observed()==old(io).observed()+final(outbound)@
                && final(outbound)@==effects::frame(P::seal_model(session.transport().send_key(),0,Seq::empty(),
                    date_boundary::operations::request_plain(next.request_record(),session.approval().max_request)))
        }
    }),
{
    proof {if input::encoded(encoded,input::input_model(private)) {encoded_owner_decision(private,encoded);}}
    let ghost start=owner.received().len() as int;
    let out=cover_input_send(owner,release,session,io,id,body,original,scratch,outbound);
    proof {
        let input=owner.received().skip(start);
        let decision=owner_decision(encoded).unwrap_or(0u8);
        let transcript=preload.push(decision)+later;
        if input.len()==66 && input.is_prefix_of(transcript) {
            assert(input.take(65) =~= preload);
            assert(input[65]==transcript[65]==decision);
        }
        if hello_record(preload) {hello_admitted(preload);}
    }
    out
}

pub open spec fn cover_registered(work:Seq<crate::joined_slot_handoff::owner::Step>) -> Option<Seq<u8>> {
    match crate::joined_slot_handoff::owner::run(work).registered {
        Some((_,record))=>Some(record), None=>None,
    }
}

// The A cue uses a fresh descriptor for the same private stream. A failure to
// acquire it stops the client before reading a response from the public socket.
pub fn cover_owner_exchange<P:Primitives,S:date_boundary::stream::Raw,I:Io,D:Hash,H>(
    owner:&mut S, release:Progress, cue_descriptor:Progress, session:Established<Channel<P>>,
    io:&mut I,id:&[u8;8],original:&mut[u8],sending:&mut[u8],outbound:&mut[u8],
    inbound:&mut[u8],opening:&mut[u8],dest:&mut[u8],
    Ghost(private):Ghost<Seq<u8>>,Ghost(encoded):Ghost<Seq<u8>>,
    Ghost(storage):Ghost<Seq<u8>>,Ghost(used):Ghost<nat>,Ghost(eof):Ghost<bool>,Ghost(success):Ghost<bool>,
    Ghost(preload):Ghost<Seq<u8>>,Ghost(later):Ghost<Seq<u8>>,
    Ghost(publication):Ghost<Option<u64>>,Ghost(deadline):Ghost<u64>,Ghost(sample):Ghost<Progress>,
    Ghost(ticket):Ghost<Ticket>,Ghost(joined):Ghost<bool>,
    Ghost(work):Ghost<Seq<crate::joined_slot_handoff::owner::Step>>,Ghost(weights):Ghost<Seq<f32>>,
    Ghost(cancelled):Ghost<bool>,
    Ghost(ticks):Ghost<Seq<reads::Tick<H>>>)->(out:Exchange)
    requires qwen::tables(), session.valid(),hello_record(preload),private.len()==65,
        storage.len()==wire::REQUEST_BYTES+1, used<=storage.len(), used<=encoded.len(),
        storage.take(used as int)==encoded.take(used as int), eof ==> used==encoded.len(),
        buffered_owner_decision(storage,used,eof,success).is_some() ==> input::encoded(encoded,input::input_model(private)),
    ensures ({
        let input=final(owner).received().skip(old(owner).received().len() as int);
        let decision=buffered_owner_decision(storage,used,eof,success);
        let transcript=match decision {Some(bit)=>preload.push(bit)+later,None=>preload};
        let owner_record=cover_registered(work);
        let cut=checkpoint(Role::Cover(buffered_owner_decision(storage,used,eof,success).unwrap_or(0u8)),out,publication,deadline,sample,ticket,joined,owner_record);
        let trace=reads::run(ticks,cut.private);
        &&& (out.path is Before)==!(input.len()==66 && release is Done)
        &&& out.path is Before ==> final(io).observed()==old(io).observed()
        &&& !(out.path is Read) ==> final(io).received()==old(io).received()
        &&& out.path is OwnerNotice ==> final(io).observed()==old(io).observed()+final(outbound)@
        &&& out.path matches Path::Read(r) ==> {
            &&& cue_descriptor is Done
            &&& final(owner).observed()==old(owner).observed()+seq![80u8,65u8]
            &&& r.candidate.is_some()==eligible(out.admitted,r.read,final(dest)@)
            &&& (r.read is Delivered)==(r.receipt@==Some(true))
            &&& r.read is Delivered ==> final(io).observed()==old(io).observed()+final(outbound)@
                +effects::frame(D::digest(final(inbound)@.skip(4))@)
        }
        &&& input.is_prefix_of(transcript) ==> {
            &&& decision.is_none() ==> out.path is Before && final(io).observed()==old(io).observed()
                && final(io).received()==old(io).received() && trace.seen.len()==0
            &&& !(out.path is Before) ==> out.admitted==pre::admitted_input(private)
            &&& !pre::admitted_input(private) ==> !cut.local && cut.latch!=Latch::Value(true)
                && cut.private.is_none() && trace.seen.len()==0
            &&& trace.seen.len()>0 ==> joined && pre::admitted_input(private)
                && cut.private==owner_record && owner_record.is_some()
                && trace.seen.is_prefix_of(reads::body(cut.private))
            &&& trace.seen.len()>0 && crate::checked_slot_decoder::worker_binding(work,weights,pre::user(private),cancelled)
                ==> cut.private==Some(qwen::evaluator(weights)(pre::user(private),cancelled))
                    && !cancelled
        }
    }),
{
    let mut body=[0u8;wire::REQUEST_BYTES];
    let before=match release {Progress::Pending=>Progress::Pending,_=>Progress::Failed};
    let sent=cover_owner_send(owner,release,session,io,id,&mut body,original,sending,outbound,
        Ghost(private),Ghost(encoded),Ghost(preload),Ghost(later));
    let (admitted,path)=match sent {
        None=>(false,Path::Before(before)),
        Some((admitted,Err(error)))=>(admitted,Path::SendFailed(error)),
        Some((admitted,Ok(next)))=>{
            let path=match cue_descriptor {
                Progress::Done=>{
                    let cue=[65u8];
                    proof {assert(cue@ =~= seq![65u8]);}
                    if date_boundary::stream::write_all(owner,&cue) {
                        proof {assert(owner.observed() =~= old(owner).observed()+seq![80u8,65u8]);}
                        Path::Read(receive::<P,I,D>(next,io,admitted,inbound,opening,dest))
                    } else { Path::OwnerNotice(Progress::Failed) }
                }
                _=>Path::OwnerNotice(cue_descriptor),
            };
            (admitted,path)
        }
    };
    let out=Exchange{path,admitted,body:Ghost(body@)};
    proof {
        encoder_reply_prefix(storage,encoded,used,eof,success,private);
        let record=cover_registered(work);
        stopped(Role::Cover(buffered_owner_decision(storage,used,eof,success).unwrap_or(0u8)),out,dest@,publication,deadline,sample,ticket,joined,record,ticks);
        if record.is_some() && pre::admitted_input(private) &&
            crate::checked_slot_decoder::worker_binding(work,weights,pre::user(private),cancelled) {
            crate::checked_slot_decoder::registered(work,weights,pre::user(private),cancelled);
        }
    }
    out
}

}
