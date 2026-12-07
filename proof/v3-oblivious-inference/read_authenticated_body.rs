//! Local handoff from the genuine enrolled reader to the one-shot byte-count model.
use crate::{joint as j,isolated_counts as count, readiness_checkpoint::qualifying};
use date_boundary::{client::{PaddedAwaiting,ReadResult},effects::{Hash,Io},noise_nk::Primitives};
use crate::{isolated_application as app, isolated_stream as stream, receipt_time_profile as profile};
use vstd::prelude::*;

verus! {
pub open spec fn candidate(out:ReadResult,dest:Seq<u8>)->Option<Seq<u8>> {
    match out {
        ReadResult::Delivered(0,26) if qualifying(dest.subrange(10,26))=>Some(dest.subrange(10,26)),
        _=>None,
    }
}
pub open spec fn opened<P:Primitives>(key:Seq<u8>,wire:Seq<u8>,receipt:bool)->Option<Seq<u8>> {
    if !receipt {None} else {
        match P::open_model(key,0,Seq::empty(),wire.skip(4)) {
            Some(raw) if raw.len()>=30 && 256*(raw[2] as int)+raw[3] as int==26 &&
                raw[13]==0 && qualifying(raw.subrange(14,30))=>Some(raw.subrange(14,30)),
            _=>None,
        }
    }
}

// This is a candidate for registration. Registration can still miss its cutoff.
pub fn read<P:Primitives,I:Io,D:Hash>(awaiting:PaddedAwaiting<P>,io:&mut I,
    wire:&mut[u8;50],scratch:&mut[u8],dest:&mut[u8])
    ->(out:ReadResult)
    requires awaiting.valid(),
    ensures ({
        let key=awaiting.transport().receive_key();
        let consumed=final(io).received().len() as int-old(io).received().len();
        let written=final(io).observed().len() as int-old(io).observed().len();
        let body=candidate(out,final(dest)@);
        &&& (out matches ReadResult::Delivered(_,n) ==> {
            &&& final(io).received()==old(io).received()+final(wire)@
            &&& date_boundary::records::response_valid(final(dest)@.take(n as int),awaiting.request_id(),awaiting.approval().max_response as usize)
            &&& final(io).observed()==old(io).observed()+date_boundary::effects::frame(D::digest(final(wire)@.skip(4))@)
        })
        &&& (out is WrongCapacity)==(awaiting.approval().max_response!=16)
        &&& out is WrongCapacity ==> consumed==0 && final(wire)@==old(wire)@
        &&& !crate::receipt_transport_cut::response_slot_available(awaiting) ==>
            body.is_none() && final(io).observed()==old(io).observed()
        &&& I::complete_by_count() ==> ((out is Delivered)==(written==36))
        &&& old(io).observed().is_prefix_of(final(io).observed())
        &&& body==opened::<P>(key,final(wire)@,out is Delivered)
        &&& body matches Some(bytes) ==> bytes.len()==16 && consumed==50 && written==36
        &&& consumed<50 || written<36 ==> body.is_none()
    }),
{
    let mut attempt=Ghost(None);
    let out=awaiting.read_and_deliver::<I,D>(io,wire,scratch,dest,&mut attempt);
    proof {
        let before=old(io).observed();
        if out is Delivered || out is Undelivered {
            let packet=date_boundary::effects::frame(D::digest(wire@.skip(4))@);
            let k=choose|k:int| 0<=k<=packet.len() && io.observed()==before+packet.take(k);
            assert((before+packet.take(k)).take(before.len() as int) =~= before);
        }
        if let ReadResult::Delivered(code,n)=out {
            let raw=P::open_model(awaiting.transport().receive_key(),0,Seq::empty(),wire@.skip(4)).unwrap();
            let m=dest@.take(n as int);
            assert(raw[13]==m[9]);
            if n==26 {
                assert(dest@.subrange(10,26) =~= raw.subrange(14,30)) by {
                    assert forall|i:int| 0<=i<16 implies #[trigger] dest@.subrange(10,26)[i]==raw.subrange(14,30)[i] by {
                        assert(m[10+i]==raw.subrange(4,30)[10+i]);
                    }
                }
            }
        }
    }
    out
}

pub open spec fn buffer(body:Option<Seq<u8>>)->count::State<Seq<u8>> {
    match body {Some(b)=>count::State::Body(b),None=>count::State::Closed}
}
pub open spec fn counter(present:bool)->count::State<nat> {
    if present {count::State::Body(16)} else {count::State::Closed}
}
// Other observations, including clocks and private deliveries, retain their
// own driver. The guess changes only the read count. Duplicate offers after
// the one-shot handoff cannot install another body in either state.
pub type Driver<M,U,A,C,O> = spec_fn(M,U,A,C)->(M,count::Io,O,Seq<j::PrivateReply>);
pub type Row<O> = (O,count::Count);
pub open spec fn byte_world<M,U,A,C,O>(driver:Driver<M,U,A,C,O>)
    ->j::World<(M,count::State<Seq<u8>>),C,Row<O>,U,A> {
    |s:(M,count::State<Seq<u8>>),u:U,a:A,c:C| {
        let (m,op,o,p)=driver(s.0,u,a,c);
        let (b,n)=count::transfer(s.1,op,arbitrary());((m,b),(o,n),p)
    }
}
pub open spec fn count_world<M,U,A,C,O>(driver:Driver<M,U,A,C,O>)
    ->j::World<(M,count::State<nat>),C,Row<O>,U,A> {
    |s:(M,count::State<nat>),u:U,a:A,c:C| {
        let (m,op,o,p)=driver(s.0,u,a,c);
        let (b,n)=count::count(s.1,op);((m,b),(o,n),p)
    }
}
proof fn replay<M,U,A,C,O>(driver:Driver<M,U,A,C,O>,m:M,b:count::State<Seq<u8>>,
    e:j::Env<Row<O>,U>,f:j::Host<Row<O>,A>,h:j::History<Row<O>>,coins:Seq<C>)
    ensures j::run(byte_world(driver),e,f,(m,b),h,coins)==
        j::run(count_world(driver),e,f,(m,count::remaining(b)),h,coins),
    decreases coins.len(),
{
    if coins.len()>0 && e(h).is_some() {
        let cmd=e(h).unwrap();let c=coins[0];let a=f(j::host_history(h),cmd.1);
        let (next,op,_,_)=driver(m,cmd.0,a,c);count::count_step(b,op,arbitrary());
        let (s,row)=j::advance(byte_world(driver),f,(m,b),h,cmd,c);
        let (r,other)=j::advance(count_world(driver),f,(m,count::remaining(b)),h,cmd,c);
        assert(r==(s.0,count::remaining(s.1)) && other==row);
        replay(driver,next,s.1,e,f,h.push(row),coins.skip(1));
    }
}
pub proof fn ticket<M,U,A,C,O>(body:Option<Seq<u8>>,driver:Driver<M,U,A,C,O>,m:M,
    e:j::Env<Row<O>,U>,f:j::Host<Row<O>,A>,h:j::History<Row<O>>,coins:Seq<C>)
    requires body matches Some(b) ==> b.len()==16,
    ensures ({
        let actual=j::run(byte_world(driver),e,f,(m,buffer(body)),h,coins);
        let simulated=|guess:bool| j::run(count_world(driver),e,f,(m,counter(guess)),h,coins);
        &&& actual==simulated(body.is_some())
        &&& (if actual==simulated(false) {1nat} else {0nat})+
            (if actual==simulated(true) {1nat} else {0nat})>=1
    }),
{
    assert(count::remaining(buffer(body))==counter(body.is_some()));
    replay(driver,m,buffer(body),e,f,h,coins);
}

pub open spec fn registered(out:ReadResult,dest:Seq<u8>,at:Option<nat>,cut:nat)->Option<Seq<u8>> {
    if crate::receipt_delivery::on_time(at,cut) {candidate(out,dest)} else {None}
}
// The registered record remains private until the epoch reaches its cutoff.
pub open spec fn released(out:ReadResult,dest:Seq<u8>,at:Option<nat>,cut:nat,reached:bool)->Option<Seq<u8>> {
    if reached {registered(out,dest,at,cut)} else {None}
}
// Project one genuine transport return through the existing addressed handoff.
// The enrollment address, grant and cutoff are supplied by the epoch.
pub open spec fn handoff_world(destination:j::Address,grant:bool,record:Option<Seq<u8>>)
    ->j::World<(),(),(),Seq<u8>,()> {
    |s:(),u:Seq<u8>,a:(),c:()| ((),(),app::delivered(destination,if grant {record} else {None}))
}
pub fn read_for_sealed_recipient<P:Primitives,I:Io,D:Hash>(awaiting:PaddedAwaiting<P>,io:&mut I,
    wire:&mut[u8;50],scratch:&mut[u8],dest:&mut[u8],Ghost(owner):Ghost<j::Address>,
    Ghost(destination):Ghost<j::Address>,Ghost(grant):Ghost<bool>,Ghost(at):Ghost<Option<nat>>,
    Ghost(cut):Ghost<nat>,Ghost(reached):Ghost<bool>,Ghost(cap):Ghost<nat>)->(out:ReadResult)
    requires awaiting.valid(),
    ensures ({
        let w=handoff_world(destination,grant,released(out,final(dest)@,at,cut,reached));
        let row=profile::sealed_recipient(w,owner,|b:Seq<u8>|crate::sealed_reader::text(b))(
            ((),profile::SealedReader::Waiting),(Seq::empty(),stream::Read::UpTo(cap)),(),());
        let record=if reached && (at matches Some(t) && t<cut) && grant && destination==owner {
            opened::<P>(awaiting.transport().receive_key(),final(wire)@,out is Delivered)
        } else {None};
        let consumed=final(io).received().len() as int-old(io).received().len();
        let written=final(io).observed().len() as int-old(io).observed().len();
        &&& (consumed<50 || written<36) ==> record.is_none()
        &&& stream::handoff(w((),Seq::empty(),(),()).2,owner)==record
        &&& match crate::isolated_qwen::render(record) {
            None=>row.0.1==profile::SealedReader::Waiting && row.2.len()==0,
            Some(body)=>{
                let (rest,part)=crate::sealed_reader::sealed_piece(body,cap);
                let reply=match part {Some(bytes)=>j::Reply::Record(bytes),None=>j::Reply::Closed};
                row.0.1==profile::SealedReader::Body(rest) && row.2==seq![j::PrivateReply{address:owner,reply}]
            },
        }
    }),
{
    let out=read::<P,I,D>(awaiting,io,wire,scratch,dest);
    proof {
        let w=handoff_world(destination,grant,released(out,dest@,at,cut,reached));
        profile::qwen_first_read(w,owner,(),Seq::empty(),(),(),cap);
    }
    out
}
pub fn application<P:Primitives,I:Io,D:Hash,M,U,A,C,O>(awaiting:PaddedAwaiting<P>,io:&mut I,
    wire:&mut[u8;50],scratch:&mut[u8],dest:&mut[u8],
    Ghost(at):Ghost<Option<nat>>,Ghost(cut):Ghost<nat>,Ghost(driver):Ghost<Driver<M,U,A,C,O>>,
    Ghost(m):Ghost<M>,Ghost(e):Ghost<j::Env<Row<O>,U>>,Ghost(f):Ghost<j::Host<Row<O>,A>>,
    Ghost(h):Ghost<j::History<Row<O>>>,Ghost(coins):Ghost<Seq<C>>)->(out:ReadResult)
    requires awaiting.valid(),
    ensures ({
        let body=registered(out,final(dest)@,at,cut);
        let sent=final(io).observed().len() as int-old(io).observed().len();
        let consumed=final(io).received().len() as int-old(io).received().len();
        let act=j::run(byte_world(driver),e,f,(m,buffer(body)),h,coins);
        let sim=|guess:bool|j::run(count_world(driver),e,f,(m,counter(guess)),h,coins);
        &&& body.is_some()==crate::receipt_transport_cut::genuine_slot(out,final(dest)@,at,cut)
        &&& !crate::receipt_transport_cut::response_slot_available(awaiting) ==>
            body.is_none() && final(io).observed()==old(io).observed()
        &&& I::complete_by_count() ==> ((out is Delivered)==(sent==36))
        &&& body==if crate::receipt_delivery::on_time(at,cut) {
            opened::<P>(awaiting.transport().receive_key(),final(wire)@,out is Delivered)
        } else {None}
        &&& (consumed<50 || sent<36 || !crate::receipt_delivery::on_time(at,cut)) ==> act==sim(false)
        &&& act==sim(body.is_some())
        &&& (if act==sim(false) {1nat} else {0nat})+(if act==sim(true) {1nat} else {0nat})>=1
    }),
{
    let out=read::<P,I,D>(awaiting,io,wire,scratch,dest);
    proof {ticket(registered(out,dest@,at,cut),driver,m,e,f,h,coins);}
    out
}
// Compose the checked client entry points for one request on an established session.
pub fn exchange<P:Primitives,I:Io,D:Hash>(session:date_boundary::client::Established<date_boundary::noise_nk::Channel<P>>,
    io:&mut I,id:&[u8;8],request:&[u8],original:&mut[u8],send_scratch:&mut[u8],send_wire:&mut[u8],
    wire:&mut[u8;50],scratch:&mut[u8],dest:&mut[u8])
    ->(result:Result<ReadResult,date_boundary::effects::Error>)
    requires session.valid(),
    ensures match result {
        Err(e) => {
            &&& final(io).received()==old(io).received() && final(wire)@==old(wire)@ && final(dest)@==old(dest)@
            &&& match e {
                date_boundary::effects::Error::Io => date_boundary::effects::extension(old(io).observed(),final(io).observed(),final(send_wire)@),
                date_boundary::effects::Error::Protocol => final(io).observed()==old(io).observed(),
                _=>false,
            }
        },
        Ok(out) => {
            let sent=old(io).observed()+final(send_wire)@;
            &&& sent.is_prefix_of(final(io).observed())
            &&& (out is WrongCapacity)==(session.approval().max_response!=16)
            &&& candidate(out,final(dest)@)==opened::<P>(session.transport().receive_key(),final(wire)@,out is Delivered)
            &&& (out matches ReadResult::Delivered(_,n) ==> {
                &&& date_boundary::records::response_valid(final(dest)@.take(n as int),id@,session.approval().max_response as usize)
                &&& final(io).observed()==sent+date_boundary::effects::frame(D::digest(final(wire)@.skip(4))@)
            })
        },
    },
{
    let awaiting=session.send_framed_request(io,id,request,original,send_scratch,send_wire)?;
    Ok(read::<P,I,D>(awaiting,io,wire,scratch,dest))
}

}
