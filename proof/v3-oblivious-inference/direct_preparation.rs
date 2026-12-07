//! The strict direct producer registers the stdout of one enrolled prepare
//! process. No standby grant, command pipe or independent candidate is used.
use crate::{isolated_qwen as qwen,immutable_checkpoint_handoff as file,
    checked_slot_reads as reads,checked_slot_reconstruction as view,joined_slot_handoff as slot,
    joint as j};
use confined_inference::{decoder::{Decoder,bf16_weights},native_float,qwen3,v3_prompt,v3_wire};
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
use vstd::prelude::*;

verus! {

// The single pipe is fresh. A write admits a prefix of the remaining encoded
// record; a read copies a prefix of the already admitted, unread suffix.
// Hidden progress and the parent observing process exit are independent cuts.
pub enum Cut { Write(nat), Read(nat), CloseWriter, ReadEof, Status(int), Failed,
    Register(int), Ticket { at:int, local:bool }, Other }
pub struct State {
    pub emitted:nat, pub collected:Seq<u8>, pub closed:bool, pub eof:bool,
    pub status:Option<int>, pub failed:bool, pub registered:Option<(int,Seq<u8>)>,
    pub bit:Option<bool>, pub frozen:Option<Seq<u8>>,
}
pub open spec fn initial()->State {
    State {emitted:0,collected:Seq::empty(),closed:false,eof:false,status:None,failed:false,
        registered:None,bit:None,frozen:None}
}
pub open spec fn step(s:State,c:Cut,record:Seq<u8>)->State {
    match c {
        Cut::Write(n) if !s.closed && s.emitted+n<=record.len() => State{emitted:s.emitted+n,..s},
        Cut::Read(n) if !s.eof && s.collected.len()+n<=s.emitted => {
            let pos=s.collected.len();
            State{collected:s.collected+record.subrange(pos as int,(pos+n) as int),..s}
        },
        Cut::CloseWriter => State{closed:true,..s},
        Cut::ReadEof if s.closed && s.collected.len()==s.emitted => State{eof:true,..s},
        Cut::Status(code) if s.status.is_none() => State{status:Some(code),..s},
        Cut::Failed => State{failed:true,..s},
        // subprocess.run(check=True) has drained stdout and observed success;
        // prepare_record checks length and magic before taking the lock.
        Cut::Register(t) if !s.failed && s.eof && s.status==Some(0) && s.registered.is_none()
            && s.collected.len()==16 && s.collected.take(4)==seq![86u8,51,65,49]
            => State{registered:Some((t,s.collected)),..s},
        Cut::Ticket{at,local} if at>=0 && s.bit.is_none() => {
            let yes=local && s.registered.is_some() && s.registered.unwrap().0<0;
            State{bit:Some(yes),frozen:if yes {Some(s.registered.unwrap().1)} else {None},..s}
        },
        _=>s,
    }
}
pub open spec fn run(cuts:Seq<Cut>,record:Seq<u8>)->State decreases cuts.len() {
    if cuts.len()==0 {initial()} else {step(run(cuts.drop_last(),record),cuts.last(),record)}
}
pub proof fn provenance(cuts:Seq<Cut>,record:Seq<u8>)
    requires record.len()==16,
    ensures ({
        let s=run(cuts,record);
        &&& s.collected.len()<=s.emitted<=record.len()
        &&& s.collected==record.take(s.collected.len() as int)
        &&& s.eof ==> s.closed && s.collected.len()==s.emitted
        &&& s.registered.is_some() ==> s.eof && s.status==Some(0) && s.registered.unwrap().1==record
        &&& (s.frozen.is_some()==(s.bit==Some(true)))
        &&& s.frozen.is_some() ==> s.frozen==Some(record) && s.registered.is_some()
                                    && s.registered.unwrap().0<0
    })
    decreases cuts.len(),
{
    if cuts.len()>0 {
        let p=cuts.drop_last(); provenance(p,record);
        let s=run(p,record);
        if let Cut::Read(n)=cuts.last() {
            let pos=s.collected.len();
            if pos+n<=s.emitted {
                assert(s.collected+record.subrange(pos as int,(pos+n) as int) =~= record.take((pos+n) as int));
            }
        }
        if s.collected.len()==16 {assert(s.collected =~= record);}
    }
}

// Start at the verified ordinary generation entry on the actual checkpoint
// bytes. The accepted 16-byte result is exactly what the private descriptor
// supplies to its enrolled writer. This wrapper also covers setup rejection.
pub fn prepare<F:FnMut()->bool>(image:&[u8],cache:&mut [u32],logits:&mut [f32],
    budget:usize,user:&str,cancelled:F,Ghost(cuts):Ghost<Seq<Cut>>)->(out:Option<qwen::Answer>)
    requires qwen::tables(),native_float::native_model(),forall|f:F| f.requires(()),
    ensures out.is_some()==qwen::fits(image@.len(),old(cache)@.len(),old(logits)@.len(),budget as nat),
        out matches Some(result) ==> result.is_ok()==(user.spec_bytes().len()<=v3_prompt::INPUT_BYTES),
        out matches Some(Ok((record,stop))) ==> ({
            let eval=qwen::evaluator(bf16_weights(image@))(user.spec_bytes(),stop);
            let s=run(cuts,record@);
            &&& record@==eval
            &&& s.registered.is_some() ==> s.registered.unwrap().1==eval
            &&& s.frozen.is_some() ==> s.frozen==Some(eval)
        }),
{
    let out=qwen::from_checkpoint(image,cache,logits,budget,user,true,cancelled);
    proof {if let Some(Ok((record,_)))=out {provenance(cuts,record@);}}
    out
}

// The protected helper may receive a different UTF-8 spelling of the
// admitted user text. Bind both preparations to the authenticated wire
// request. This concerns the record; the public cost of preparation can
// still differ. The shared request and texts are proof/private inputs.
pub fn prepare_for_request<F:FnMut()->bool>(decoder:&mut Decoder,user:&str,logits:&mut [f32],
    cancelled:F,Ghost(request):Ghost<Seq<u8>>,Ghost(admitted):Ghost<Seq<u8>>,
    Ghost(cuts):Ghost<Seq<Cut>>)->(out:Option<([u8;v3_wire::RESPONSE_BYTES],bool)>)
    requires native_float::native_model(),old(decoder).valid(),
        old(decoder).limit()>=v3_prompt::PREFILL_SLOTS+2,old(logits).len()==qwen3::VOCAB,
        forall|f:F| f.requires(()),qwen::request_for(user.spec_bytes(),request),
        qwen::request_for(admitted,request),
    ensures out.is_some(),out matches Some((record,stop)) ==> ({
        let expected=qwen::evaluator(old(decoder).model_weights())(admitted,stop);
        let s=run(cuts,record@);
        &&& record@==expected && expected==qwen::evaluator(old(decoder).model_weights())(user.spec_bytes(),stop)
        &&& s.frozen.is_some() ==> s.frozen==Some(expected)
    }),
{
    let ghost weights=decoder.model_weights();
    let out=crate::queue_publication::reference_user(decoder,user,logits,cancelled,Ghost(request));
    proof {
        let (record,stop)=out.unwrap();
        qwen::implements(weights,user.spec_bytes(),request,record@,stop);
        qwen::implements(weights,admitted,request,record@,stop);
        provenance(cuts,record@);
    }
    out
}

// Applies to every relative ordering of preparation, the actual one-shot
// ticket, slot-control cuts and recipient observation prefix. Their custody
// alone is needed for byte integrity. Other causal/timing constraints of
// Linux are still needed to reproduce the distribution of these cuts.
pub proof fn checked_history<H,D,A>(image:Seq<u8>,selected:Seq<u8>,hash:Seq<file::Reply>,load:Seq<file::Reply>,
    mode:file::Mode,digest:spec_fn(Seq<u8>)->D,user:Seq<u8>,stopped:bool,
    record:Seq<u8>,prep:Seq<Cut>,ticks:Seq<reads::Tick<H>>,addr:j::Address,
    policy:spec_fn(view::View<H>)->Option<A>,test:spec_fn(view::View<H>)->bool)
    requires file::faithful(image,hash,file::Mode::HashBySize),file::faithful(image,load,mode),
        file::pass(hash,file::Mode::HashBySize,image.len()).phase is Done,
        file::pass(load,mode,image.len()).phase is Done,
        digest(file::pass(hash,file::Mode::HashBySize,image.len()).bytes)==digest(selected),
        record.len()==16,record==qwen::evaluator(bf16_weights(file::pass(load,mode,image.len()).bytes))(user,stopped),
    ensures ({
        let s=run(prep,record);
        let r=reads::run(ticks,s.frozen);
        let body=reads::body(Some(qwen::evaluator(bf16_weights(selected))(user,stopped)));
        &&& slot::run(r.cuts,s.frozen).input.is_some() ==> s.bit==Some(true) && s.registered.is_some()
            && s.registered.unwrap().0<0 && slot::run(r.cuts,s.frozen).input==Some(record)
        &&& s.bit!=Some(true) ==> reads::collected(r.history).len()==0
        &&& (image!=selected && digest(image)==digest(selected)) ||
            forall|k:nat| k<=r.history.len() ==> ({
                let reduced=#[trigger] view::pack(r.history,addr).take(k as int);
                let actual=view::bind(r.history,addr).take(k as int);
                let restored=view::restore(reduced,body);
                &&& actual==restored && policy(actual)==policy(restored) && test(actual)==test(restored)
            })
    }),
{
    file::checked_decoder_image(image,selected,hash,load,mode,digest);
    file::exact_prefix(image,load,mode);
    provenance(prep,record);
    let s=run(prep,record);
    let r=reads::run(ticks,s.frozen);
    reads::stopped_reads(ticks,s.frozen);
    slot::stopped(r.cuts,s.frozen);
    let bytes=reads::collected(r.history);
    assert(bytes.is_prefix_of(reads::body(s.frozen)));
    if bytes.len()==0 {assert(bytes =~= Seq::<u8>::empty());}
    if image==selected {
        view::all_stops(r.history,addr,reads::body(Some(record)),policy,test);
    }
}
}

use date_boundary::{composition::Transport,handshake::Session,client::{Established,PaddedAwaiting},effects::{Error,Io},noise_nk::{Channel,Primitives}};
verus! {

// Proof-only link between the enrolled upstream client's one-use return
// token and the fixed-width Qwen request inside its authenticated envelope.
pub open spec fn bound_request<P:Primitives>(next:PaddedAwaiting<P>,channel:(Session,Seq<Seq<u8>>),
    id:Seq<u8>,user:Seq<u8>)->bool {
    let body=next.request_record().skip(9);
    next.valid() && next.transport().session()==channel.0 && next.transport().transcript()==channel.1 &&
        next.request_id()==id && id.len()==8 &&
        next.request_record()==date_boundary::packet_game::request(id,body) &&
        qwen::request_for(user,body)
}

// This entry point belongs to the upstream client. A successful return
// records the actual encrypted frame accepted by its I/O interface. It
// does not assert that a peer has already read or processed the frame.
pub fn send_admitted<P:Primitives,I:Io>(session:Established<Channel<P>>,io:&mut I,
    id:&[u8;8],admitted:&str,original:&mut[u8],scratch:&mut[u8],wire:&mut[u8])
    ->(out:Option<Result<PaddedAwaiting<P>,Error>>)
    requires session.valid(),qwen::tables(),
    ensures out.is_some()==(admitted.spec_bytes().len()<=v3_prompt::INPUT_BYTES),
        final(io).received()==old(io).received(),
        out.is_none() || out==Some(Err(Error::Protocol)) ==> final(io).observed()==old(io).observed(),
        out==Some(Err(Error::Io)) ==> date_boundary::effects::extension(
            old(io).observed(),final(io).observed(),final(wire)@),
        out matches Some(Ok(next)) ==> ({
            let plain=date_boundary::operations::request_plain(next.request_record(),session.approval().max_request);
            let cipher=P::seal_model(session.transport().send_key(),0,Seq::empty(),plain);
            &&& bound_request(next,(session.transport().session(),session.transport().transcript()),id@,admitted.spec_bytes())
            &&& final(wire)@==date_boundary::effects::frame(cipher)
            &&& final(io).observed()==old(io).observed()+final(wire)@
            &&& final(wire).len()==session.approval().max_request+33
            &&& next.transport().receive_key()==session.transport().receive_key()
            &&& !next.transport().failed() && next.transport().receive_used()==session.transport().receive_used()
            &&& next.approval()==session.approval()
        }),
{
    let request=crate::queue_publication::client_request(admitted).ok()?;
    let out=session.send_framed_request(io,id,&request,original,scratch,wire);
    proof {
        if let Ok(next)=&out {assert(next.request_record().skip(9) =~= request@);}
    }
    Some(out)
}

// This separate invocation is the protected direct helper, scoped to the
// session and request token of the authorized upstream client. Its input
// must prepare the same private token sequence. No scheduling relation or
// genuine-prompt transmission on the cover socket follows from this link.
pub fn prepare_sent_history<P:Primitives,F:FnMut()->bool,H,D,A>(loaded:&[u8],cache:&mut[u32],logits:&mut[f32],
    budget:usize,helper:&str,cancelled:F,Ghost(next):Ghost<PaddedAwaiting<P>>,
    Ghost(channel):Ghost<(Session,Seq<Seq<u8>>)>,Ghost(id):Ghost<Seq<u8>>,Ghost(admitted):Ghost<Seq<u8>>,
    Ghost(image):Ghost<Seq<u8>>,Ghost(selected):Ghost<Seq<u8>>,
    Ghost(hash):Ghost<Seq<file::Reply>>,Ghost(load):Ghost<Seq<file::Reply>>,Ghost(mode):Ghost<file::Mode>,
    Ghost(digest):Ghost<spec_fn(Seq<u8>)->D>,Ghost(prep):Ghost<Seq<Cut>>,
    Ghost(ticks):Ghost<Seq<reads::Tick<H>>>,Ghost(addr):Ghost<j::Address>,
    Ghost(policy):Ghost<spec_fn(view::View<H>)->Option<A>>,Ghost(test):Ghost<spec_fn(view::View<H>)->bool>)
    ->(out:Option<([u8;v3_wire::RESPONSE_BYTES],bool)>)
    requires native_float::native_model(),forall|f:F| f.requires(()),bound_request(next,channel,id,admitted),
        qwen::request_for(helper.spec_bytes(),next.request_record().skip(9)),
        file::faithful(image,hash,file::Mode::HashBySize),file::faithful(image,load,mode),
        file::pass(hash,file::Mode::HashBySize,image.len()).phase is Done,
        file::pass(load,mode,image.len()).phase is Done,
        digest(file::pass(hash,file::Mode::HashBySize,image.len()).bytes)==digest(selected),
        loaded@==file::pass(load,mode,image.len()).bytes,
    ensures out.is_some()==qwen::fits(loaded@.len(),old(cache)@.len(),old(logits)@.len(),budget as nat),
        out matches Some((record,stop)) ==> ({
            let expected=qwen::evaluator(bf16_weights(selected))(admitted,stop);
            let s=run(prep,record@);
            let r=reads::run(ticks,s.frozen);
            let taken=slot::run(r.cuts,s.frozen).input;
            &&& record@==qwen::evaluator(bf16_weights(loaded@))(admitted,stop)
            &&& taken.is_some() ==> taken==Some(record@) && s.bit==Some(true) &&
                s.registered.is_some() && s.registered.unwrap().0<0
            &&& s.bit!=Some(true) ==> reads::collected(r.history).len()==0
            &&& (image!=selected && digest(image)==digest(selected)) || {
                &&& record@==expected
                &&& forall|k:nat|k<=r.history.len() ==> ({
                    let reduced=#[trigger] view::pack(r.history,addr).take(k as int);
                    let actual=view::bind(r.history,addr).take(k as int);
                    let restored=view::restore(reduced,reads::body(Some(expected)));
                    &&& actual==restored && policy(actual)==policy(restored) && test(actual)==test(restored)
                })
            }
        }),
{
    let capacity=v3_prompt::PREFILL_SLOTS+2;
    let plan=qwen3::workspace_plan(capacity,2,budget)?;
    if cache.len()!=plan.cache_words || logits.len()!=qwen3::VOCAB {return None;}
    let mut decoder=Decoder::from_bf16_bytes(loaded,cache,capacity).ok()?;
    let out=prepare_for_request(&mut decoder,helper,logits,cancelled,Ghost(next.request_record().skip(9)),
                                Ghost(admitted),Ghost(prep));
    proof {
        let (record,stop)=out.unwrap();
        file::checked_decoder_image(image,selected,hash,load,mode,digest);
        file::exact_prefix(image,load,mode);
        checked_history(image,selected,hash,load,mode,digest,admitted,stop,record@,prep,ticks,addr,policy,test);
    }
    out
}
} // verus!

use date_boundary::{operations as op,handshake::Endpoint};
verus! {

// Public statement of the request formatting witness used by the private
// padded codec. The equivalence is proved by unfolding the exported opener
// predicate. The decoder still executes the original checked implementation.
pub open spec fn envelope(p:Seq<u8>,r:Seq<u8>,cap:u32)->bool {
    &&& 1<=cap<=61440 && 9<=r.len()<=9+cap && r[0]==1
    &&& p.len()==13+cap
    &&& p[0]==0 && p[1]==0 && 256*(p[2] as int)+p[3] as int==r.len()
    &&& p.subrange(4,4+r.len() as int)==r
    &&& forall|i:int| 4+r.len()<=i<p.len() ==> #[trigger] p[i]==0
}
pub open spec fn has_envelope<P:Primitives>(key:Seq<u8>,wire:Seq<u8>,cap:u32)->bool {
    match P::open_model(key,0,Seq::empty(),wire.skip(4)) {
        Some(p)=>exists|m:Seq<u8>| #[trigger] envelope(p,m,cap) && op::valid(op::Kind::Request,cap,m),
        None=>false,
    }
}
proof fn accepts_envelope<P:Primitives>(key:Seq<u8>,wire:Seq<u8>,cap:u32,m:Seq<u8>)
    requires P::open_model(key,0,Seq::empty(),wire.skip(4)).is_some(),
        envelope(P::open_model(key,0,Seq::empty(),wire.skip(4)).unwrap(),m,cap),
        op::valid(op::Kind::Request,cap,m),
    ensures op::acceptable::<P>(op::Kind::Request,cap,key,wire),
{
    let phys=P::open_model(key,0,Seq::empty(),wire.skip(4));
    assert(exists|r:Seq<u8>| #[trigger] envelope(phys.unwrap(),r,cap) && op::valid(op::Kind::Request,cap,r));
    assert(has_envelope::<P>(key,wire,cap));
    assert(has_envelope::<P>(key,wire,cap)==op::acceptable::<P>(op::Kind::Request,cap,key,wire)) by(compute);
}

proof fn canonical_plain(record:Seq<u8>,cap:u32)
    requires op::valid(op::Kind::Request,cap,record),
    ensures op::request_plain(record,cap).len()==13+cap,
        op::request_plain(record,cap).subrange(4,4+record.len() as int)==record,
        envelope(op::request_plain(record,cap),record,cap),
{
    let p=op::request_plain(record,cap);
    assert(9<=record.len()<=9+cap && cap<=61440);
    assert(0<=record.len()/256<256 && 0<=record.len()%256<256);
    assert(p.subrange(4,4+record.len() as int) =~= record);
    assert forall|i:int|4+record.len()<=i<p.len() implies #[trigger] p[i]==0 by {}
    op::request_encoding(p,record,cap);
}

proof fn ready_frame(c:Seq<u8>,cap:u32,scratch:nat,dest:nat)
    requires 1<=cap<=61440,c.len()==29+cap,scratch==13+cap,dest>=9+cap,
    ensures op::open_ready(op::Kind::Request,cap,date_boundary::effects::frame(c),scratch,dest),
{
    let wire=date_boundary::effects::frame(c);
    let n=c.len() as u32;
    assert(n<65536);
    assert((n>>24) as u8==0 && (n>>16) as u8==0 &&
           ((n>>8) as u8 as u32)*256u32+(n as u8 as u32)==n) by(bit_vector)
        requires n<65536;
    assert(date_boundary::offer::word(wire,0)==n);
}

// This is the enrolled fixed-size request reader followed by the padded
// server's in-place Kind::Request opener, the same core used by its single-use
// request gate. A short read never invokes the opener. A complete unrelated
// frame is checked under ordinary server rules and gets no sender attribution.
pub enum PeerRead { Incomplete, Refused, Opened(usize) }
pub open spec fn enrolled_frame<P:Primitives>(peer:Channel<P>,next:PaddedAwaiting<P>,
    channel:(Session,Seq<Seq<u8>>),id:Seq<u8>,user:Seq<u8>,sender_key:Seq<u8>,sent:Seq<u8>,
    cap:u32,width:nat,scratch:nat,dest:nat)->bool {
    &&& bound_request(next,channel,id,user) && peer.session()==channel.0 && peer.transcript()==channel.1
    &&& peer.endpoint()==Endpoint::Server && peer.receive_key()==sender_key && !peer.failed() && !peer.receive_used()
    &&& cap==next.approval().max_request && 1<=cap<=61440 && next.request_record().len()<=9+cap
    &&& width==33+cap && scratch==13+cap && dest>=9+cap && sent.len()==33+cap
    &&& sent==date_boundary::effects::frame(P::seal_model(sender_key,0,Seq::empty(),
                    op::request_plain(next.request_record(),cap)))
}
// This condition is local to the emitted ciphertext. The ideal channel or
// primitive's correctness theorem can rule out this alternative separately.
pub open spec fn round_trip<P:Primitives>(key:Seq<u8>,sent:Seq<u8>,record:Seq<u8>,cap:u32)->bool {
    P::open_model(key,0,Seq::empty(),sent.skip(4))==Some(op::request_plain(record,cap))
}
pub fn read_sent_request<P:Primitives,I:Io>(peer:&mut Channel<P>,io:&mut I,cap:u32,
    wire:&mut[u8],scratch:&mut[u8],dest:&mut[u8],Ghost(next):Ghost<PaddedAwaiting<P>>,
    Ghost(channel):Ghost<(Session,Seq<Seq<u8>>)>,Ghost(id):Ghost<Seq<u8>>,Ghost(user):Ghost<Seq<u8>>,
    Ghost(sender_key):Ghost<Seq<u8>>,Ghost(sent_frame):Ghost<Seq<u8>>)->(out:PeerRead)
    ensures final(io).observed()==old(io).observed(),
        date_boundary::fixed_read::consumed(old(io).received(),final(io).received(),final(wire)@,!(out is Incomplete)),
        final(peer).send_key()==old(peer).send_key(), final(peer).send_used()==old(peer).send_used(),
        out is Opened ==> !final(peer).failed(),
        out is Incomplete ==> *final(peer)==*old(peer) && final(dest)@==old(dest)@,
        out is Refused ==> op::zero(final(dest)@),
        out matches PeerRead::Opened(n) ==> n<=final(dest).len() &&
            op::valid(op::Kind::Request,cap,final(dest)@.take(n as int)) && final(peer).receive_used(),
        !(out is Incomplete) ==> ((out is Opened)==(!old(peer).failed() && !old(peer).receive_used() &&
            op::open_ready(op::Kind::Request,cap,final(wire)@,old(scratch)@.len(),old(dest)@.len()) &&
            op::acceptable::<P>(op::Kind::Request,cap,old(peer).receive_key(),final(wire)@))),
        enrolled_frame(*old(peer),next,channel,id,user,sender_key,sent_frame,cap,old(wire)@.len(),
            old(scratch)@.len(),old(dest)@.len()) && final(io).received()==old(io).received()+sent_frame
            ==> !round_trip::<P>(sender_key,sent_frame,next.request_record(),cap) || ({
            let n=next.request_record().len();
            let body=final(dest)@.subrange(9,n as int);
            &&& out==PeerRead::Opened(n as usize)
            &&& final(dest)@.take(n as int)==next.request_record() && final(dest)@.subrange(1,9)==id
            &&& body==next.request_record().skip(9) && qwen::request_for(user,body)
            &&& final(peer).received()==old(peer).received().push(op::request_plain(next.request_record(),cap))
            &&& final(peer).session()==channel.0 && final(peer).transcript()==channel.1
        }),
{
    let ghost prior=io.received();
    let ghost enrolled=enrolled_frame(*peer,next,channel,id,user,sender_key,sent_frame,cap,wire@.len(),
        scratch@.len(),dest@.len());
    if !date_boundary::fixed_read::read(io,wire) {return PeerRead::Incomplete;}
    let ghost m=next.request_record();
    let ghost padded=op::request_plain(m,cap);
    let ghost cipher=P::seal_model(sender_key,0,Seq::empty(),padded);
    let ghost same=enrolled && io.received()==prior+sent_frame && round_trip::<P>(sender_key,sent_frame,m,cap);
    proof {
        if same {
            assert(prior+wire@==prior+sent_frame);
            assert forall|i:int|0<=i<wire@.len() implies #[trigger] wire@[i]==sent_frame[i] by {
                assert((prior+wire@)[prior.len() as int+i]==wire@[i]);
                assert((prior+sent_frame)[prior.len() as int+i]==sent_frame[i]);
            }
            assert(wire@ =~= sent_frame);
            assert(wire@.skip(4) =~= cipher);
            assert(op::valid(op::Kind::Request,cap,m));
            canonical_plain(m,cap);
            assert(P::open_model(sender_key,0,Seq::empty(),cipher)==Some(padded));
            ready_frame(cipher,cap,scratch@.len(),dest@.len());
            accepts_envelope::<P>(sender_key,wire@,cap,m);
        }
    }
    let opened=op::open(peer,&op::Kind::Request,cap,wire,scratch,dest);
    proof {
        if same {
            assert(opened.is_some());
            let n=opened.unwrap();
            let r=dest@.take(n as int);
            assert(peer.received().last()==padded);
            op::request_encoding(padded,r,cap);
            assert(padded.subrange(4,4+n as int) =~= r);
            assert(padded[2] as int*256+padded[3] as int==m.len());
            assert(padded[2] as int*256+padded[3] as int==r.len());
            assert(m==r);
            assert(m==date_boundary::packet_game::request(id,m.skip(9)));
            assert(m.subrange(1,9) =~= id);
            assert(dest@.subrange(1,9) =~= m.subrange(1,9));
            assert(dest@.subrange(9,n as int) =~= m.skip(9));
        }
    }
    match opened {Some(n)=>PeerRead::Opened(n),None=>PeerRead::Refused}
}

} // verus!
