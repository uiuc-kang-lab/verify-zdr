//! One actual, addressed, returned receipt operation. The host chooses a return from
//! the endpoint address and attempted length. Only bytes the endpoint transferred
//! are included in the resulting network transcript.
use vstd::prelude::*;
use application_scheduler::{SecondReply,PrivateResponse,Outcome,application_lane::{Side,Digest},
    application_frame::Transfer, Event as WireEvent,
    flight_sessions::{TrafficOracle,first_read_pool::flight_stream::flight_history::PublicProjection},
    private_ports::ideal_port_events::Ledger};
use ideal_port_boundary::{composition::Handler as IdealHandler,noise_nk::Primitives as Noise};
use independent_private::{Original,rounds::{ReturnedCuts,Turn}};
use owned_application::{Sessions,Checkpoint,Output,PrivatePort,owned_records::Part,
    borrowed_ideal_receipt::late_private_port::Deferred};
use confined_boundary::client;
use issued_outputs::RawPort;
use run_custody::ApplicationRoute;
#[cfg(verus_keep_ghost)] use application_scheduler::receipt_window;

verus! {
#[derive(Debug,Clone,Copy,PartialEq,Eq)]
pub enum RawWrite { Bytes(usize), Error(i32) }
pub enum HostCall { Write(usize,usize,RawWrite), Flush(usize,Result<(),i32>) }

pub trait Host {
    spec fn events(&self)->Seq<HostCall>;
    fn write(&mut self,address:usize,offered:usize)->(r:RawWrite)
        requires offered>0,
        ensures r matches RawWrite::Bytes(n) ==> n<=offered,
            final(self).events()==old(self).events().push(HostCall::Write(address,offered,r));
    fn flush(&mut self,address:usize)->(r:Result<(),i32>)
        ensures final(self).events()==old(self).events().push(HostCall::Flush(address,r));
}

#[allow(inconsistent_fields)]
#[derive(Debug)]
pub enum Return {
    Write{address:usize,offered:usize,raw:RawWrite,bytes:Vec<u8>},
    Flush{address:usize,raw:Result<(),i32>},
}
impl Return {
    pub open spec fn call(&self)->HostCall{match self{
        Self::Write{address,offered,raw,..}=>HostCall::Write(*address,*offered,*raw),
        Self::Flush{address,raw}=>HostCall::Flush(*address,*raw),
    }}
    pub open spec fn physical(&self)->Seq<u8>{match self{Self::Write{bytes,..}=>bytes@,_=>Seq::empty()}}
    pub open spec fn exact(&self,address:usize,window:Option<(bool,Seq<u8>)>)->bool {
        match self {
            Self::Write{address:a,offered,raw,bytes}=>window matches Some((false,s)) &&
                *a==address && *offered==s.len()>0 &&
                match raw { RawWrite::Bytes(n)=> *n<=s.len() && bytes@==s.take(*n as int), RawWrite::Error(_)=>bytes.len()==0 },
            Self::Flush{address:a,..}=>*a==address && window==Some((true,Seq::empty())),
        }
    }
}
pub open spec fn observed<H:Host>(h:H,t:H,address:usize,window:Option<(bool,Seq<u8>)>,r:Option<Return>)->bool{
    match r{
        Some(ret)=>ret.exact(address,window) && t.events()==h.events().push(ret.call()),
        None=>t==h && (window.is_none() || window==Some((false,Seq::empty()))),
    }
}
pub open spec fn original_window<G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler>(
    l:Ledger<G,P,D,X,A>,index:usize)->Option<(bool,Seq<u8>)> where G::Reply:SecondReply {
    if l.base().view().active(index){
        let s=l.base().view().at(index);
        receipt_window(s.position(Side::Client),s.prefix(Side::Client),s.receipt_wire())
    }else{None}
}

pub fn original<G:TrafficOracle,P:PublicProjection,D:Digest,X:Noise,A:IdealHandler,T:Host>(
    l:&mut Ledger<G,P,D,X,A>,wire:usize,public_address:usize,io:&mut T)->(r:Option<Return>) where G::Reply:SecondReply
    requires old(l).valid(),
    ensures final(l).valid(),final(l).log()==old(l).log(),
        observed(*old(io),*final(io),public_address,original_window(*old(l),wire),r),
        r.is_none() ==> final(l).base().view()==old(l).base().view(),
        r matches Some(Return::Write{bytes,raw,..}) ==> {
            let b=old(l).base().view().at(wire);let a=final(l).base().view().at(wire);
            &&& a.prefix(Side::Client)==b.prefix(Side::Client)+bytes@
            &&& a.released()==b.released()
            &&& match raw {
                RawWrite::Bytes(0)=>a.position(Side::Client)==application_scheduler::Position::Application(application_scheduler::application_lane::Stage::Closed),
                RawWrite::Error(4)=>a.position(Side::Client)==b.position(Side::Client),
                RawWrite::Error(_)=>a.position(Side::Client)==application_scheduler::Position::Application(application_scheduler::application_lane::Stage::Closed),
                _=>true,
            }
        },
        r matches Some(Return::Flush{raw,..}) ==> {
            let b=old(l).base().view().at(wire);let a=final(l).base().view().at(wire);
            a.released()==(b.released() || (raw.is_ok() && b.pending().is_some()))
        },
{
    let ghost expected=original_window(*l,wire);
    let access=l.public(wire);
    assert(access.receipt()==expected);
    let Some((flush,offered))=access.receipt_offer() else{access.close_without_event();return None;};
    if flush {
        let raw=io.flush(public_address);
        access.wire_returned(Side::Client,WireEvent::Flush(raw.is_ok()));
        return Some(Return::Flush{address:public_address,raw});
    }
    if offered==0{
        assert(expected.unwrap().1 =~= Seq::<u8>::empty());
        access.close_without_event();
        return None;
    }
    let raw=io.write(public_address,offered);
    let action=match raw{
        RawWrite::Bytes(n)=>Transfer::Progress(n),
        RawWrite::Error(4)=>Transfer::Interrupted,
        RawWrite::Error(_)=>Transfer::Stopped,
    };
    let (out,_work)=access.wire_returned(Side::Client,WireEvent::Write(action));
    let Outcome::Bytes(bytes)=out else{unreachable!()};
    let out=Return::Write{address:public_address,offered,raw,bytes};
    assert(out.exact(public_address,expected));
    Some(out)
}

pub fn v2<'p,C:client::Primitives,N:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>,T:Host>(
    app:&mut Sessions<'p,C,N,R,H,P>,socket:usize,io:&mut T)->(r:Option<Return>)
    requires old(app).valid(),
    ensures final(app).valid(),final(app).log()==old(app).log(),
        observed(*old(io),*final(io),socket,old(app).receipt_window(socket),r),
        r matches Some(Return::Write{bytes,raw,..}) ==> {
            let b=old(app).receipt_writer(socket).unwrap();let a=final(app).receipt_writer(socket).unwrap();
            &&& a.wire()==b.wire() && a.cursor()==b.cursor()+bytes.len()
            &&& a.part()!=Part::Done
            &&& match raw{
                RawWrite::Bytes(0)=>a.part()==Part::Failed,RawWrite::Error(4)=>a==b,
                RawWrite::Error(_)=>a.part()==Part::Failed,_=>true,
            }
        },
        r matches Some(Return::Flush{raw,..}) ==> {
            let b=old(app).receipt_writer(socket).unwrap();let a=final(app).receipt_writer(socket).unwrap();
            &&& b.part()==Part::Flush && a.wire()==b.wire() && a.cursor()==b.cursor()
            &&& a.part()==if raw.is_ok(){Part::Done}else{Part::Failed}
        },
{
    let Some((flush,offered))=app.receipt_offer(socket) else{return None;};
    if flush {
        let raw=io.flush(socket);
        app.returned(socket,Output::Receipt,raw.is_ok());
        return Some(Return::Flush{address:socket,raw});
    }
    // A caller may have used the lower progress interface to complete a
    // header or body without yet returning the enclosing write_all.
    if offered==0{
        assert(old(app).receipt_window(socket).unwrap().1 =~= Seq::<u8>::empty());
        app.returned(socket,Output::Receipt,true);
        return None;
    }
    let ghost expected=app.receipt_window(socket).unwrap().1;
    let ghost previous=app.receipt_writer(socket).unwrap();
    assert(expected.len()==offered);
    let raw=io.write(socket,offered);
    let bytes=match raw{
        RawWrite::Bytes(0)=>{app.returned(socket,Output::Receipt,false); Vec::new()},
        RawWrite::Bytes(n)=>{
            let bytes=app.progress(socket,Output::Receipt,n);
            assert(expected==previous.wire().subrange(previous.cursor() as int,previous.limit()));
            assert(n<=previous.limit()-previous.cursor());
            assert(bytes@ =~= expected.take(n as int));
            if n==offered{app.returned(socket,Output::Receipt,true);}
            bytes
        },
        RawWrite::Error(4)=>Vec::new(),
        RawWrite::Error(_)=>{app.returned(socket,Output::Receipt,false);Vec::new()},
    };
    proof {
        assert(old(app).receipt_window(socket)==Some((false,expected)));
        match raw{
            RawWrite::Bytes(n)=>{
                assert(n<=offered);
                if n==0 {assert(bytes@ =~= expected.take(0));}
                assert(bytes@==expected.take(n as int));
            },RawWrite::Error(_)=>{assert(bytes.len()==0);}
        }
    }
    let out=Return::Write{address:socket,offered,raw,bytes};
    assert(out.exact(socket,old(app).receipt_window(socket)));
    Some(out)
}
}
