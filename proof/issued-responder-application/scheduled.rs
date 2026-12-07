verus! {
/// A branded public-length permit can activate only its own issued responder.
pub struct Issued<'r,C:crate::noise_nk::Primitives,I:crate::effects::Io> {
    seat:Seat<'r>, port:crate::bridge::Port<C,I>,
}
impl<'r> Board<'r> {
    pub fn bind_flight<C:crate::noise_nk::Primitives,I:crate::effects::Io>(&self,seat:Seat<'r>,
        reply:crate::bridge::Reply<C>,io:I)
        ->(out:Result<Issued<'r,C,I>,crate::bridge::Closed<I>>)
        requires fits(self.rows(),seat),reply.at()<=52,reply.attached(reply.returned(),reply.channel().transcript()[0]),
        ensures match out {
            Ok(s)=>s.bound() && s.seat()==seat && seat.owner().1==reply.owner().id
                && !reply.owner().to_service && reply.at()==0 && !reply.halted()
                && s.port().ready().channel()==reply.channel() && s.port().ready().limits()==reply.limits()
                && s.port().returned()==reply.returned() && s.port().input()==io.received()
                && s.port().output()==io.observed()+reply.wire() && s.port().flushes()==io.flushed().push(s.port().output()),
            Err(c)=>c.flushes()==io.flushed() && c.input()==io.received() && crate::effects::extension(io.observed(),c.output(),reply.wire())
                && (reply.at()!=0 || reply.halted() || seat.owner().1!=reply.owner().id || reply.owner().to_service ==> c.output()==io.observed()),
        },
    {
        let port=crate::bridge::commit(reply,seat.owner.1,io)?;
        Ok(Issued{seat,port})
    }
}
impl<'r,C:crate::noise_nk::Primitives,I:crate::effects::Io> Issued<'r,C,I> {
    pub closed spec fn seat(&self)->Seat<'r> {self.seat}
    pub closed spec fn port(&self)->crate::bridge::Port<C,I> {self.port}
    pub open spec fn bound(&self)->bool {
        self.port().tied() && self.seat().owner().1==self.port().returned().issue.offered.claim.context
    }
    pub fn stop(self)->(c:crate::bridge::Closed<I>)
        ensures c.input()==self.port().input(),c.output()==self.port().output(),c.flushes()==self.port().flushes(),
    {self.port.close()}

    pub fn answer(self,permit:Permit<'r>)
        ->(out:Result<crate::bridge::Awaiting<I>,crate::bridge::Closed<I>>)
        ensures ({
            let p=self.port();let r=p.ready();let n=permit.body() as nat;
            let response=crate::effects::measured_prelude::dummy_epoch::response(r,n);
            match out {
                Ok(a)=>a.flushes()==p.flushes().push(a.output()) && self.seat()==permit.seat() && n<=r.limits().1
                    && a.returned()==p.returned() && a.output()==p.output()+response
                    && crate::effects::measured_prelude::dummy_epoch::admitted(r,a.input(),p.input())
                    && a.ciphertext()==response.skip(4) && a.ciphertext().len()==n+26,
                Err(c)=>c.flushes()==p.flushes() && crate::effects::extension(p.output(),c.output(),response)
                    && (self.seat()!=permit.seat() ==> c.output()==p.output() && c.input()==p.input())
                    && (c.output()!=p.output() ==> self.seat()==permit.seat() && n<=r.limits().1
                        && crate::effects::measured_prelude::dummy_epoch::admitted(r,c.input(),p.input())),
            }
        }),
    {
        let seat=self.seat;
        if permit.seat.row!=seat.row || permit.seat.worker!=seat.worker || permit.seat.owner.0!=seat.owner.0 || permit.seat.owner.1!=seat.owner.1{
            proof {let wire=crate::effects::measured_prelude::dummy_epoch::response(self.port().ready(),permit.body as nat);
                assert(wire.take(0) =~= Seq::<u8>::empty());}
            return Err(self.port.close());
        }
        self.port.answer(permit.body)
    }
}
}

verus! {
#[derive(Copy,Clone,PartialEq,Eq)]
pub enum End { RefusedOrWriteFailed, StoppedBeforeReceipt, BadOrTruncatedReceipt, ReceiptMatches }

/// End-to-end application observation on the same owned I/O and initial transport.
pub fn complete<'r,C:crate::noise_nk::Primitives,I:crate::effects::Io,D:crate::effects::Hash>(
    owner:Issued<'r,C,I>,grant:Permit<'r>,read_receipt:bool)->(out:(End,crate::bridge::Closed<I>))
    ensures ({
        let port=owner.port();
        let ready=port.ready();
        let plain=crate::length_dummy::dummy(crate::length_dummy::Role::Response,grant.body() as nat+10);
        let cipher=C::seal_model(ready.channel().send_key(),0,Seq::<u8>::empty(),plain);
        let response=crate::effects::frame(cipher);
        let receipt=crate::effects::frame(D::digest(cipher)@);
        let c=out.1;
        &&& c.flushes()==if out.0==End::RefusedOrWriteFailed {port.flushes()} else {port.flushes().push(c.output())}
        &&& crate::effects::extension(port.output(),c.output(),response)
        &&& owner.seat()!=grant.seat() ==> out.0==End::RefusedOrWriteFailed
            && c.input()==port.input() && c.output()==port.output()
        &&& out.0!=End::RefusedOrWriteFailed ==> owner.seat()==grant.seat()
            && grant.body()<=ready.limits().1 && cipher.len()==grant.body()+26 && c.output()==port.output()+response
        &&& out.0==End::StoppedBeforeReceipt ==> !read_receipt
            && crate::effects::measured_prelude::dummy_epoch::admitted(ready,c.input(),port.input())
        &&& out.0==End::BadOrTruncatedReceipt ==> read_receipt
        &&& out.0==End::ReceiptMatches ==> read_receipt && exists|ct:Seq<u8>| {
            &&& c.input()==(port.input()+crate::effects::frame(ct))+receipt
            &&& 33<=ct.len()<=25+ready.limits().0
            &&& C::open_model(ready.channel().receive_key(),0,Seq::<u8>::empty(),ct)==
                Some(crate::length_dummy::dummy(crate::length_dummy::Role::Request,(ct.len()-16) as nat))
        }
    }),
{
    let ghost ready=owner.port().ready();
    let ghost base=owner.port().input();
    let ghost cipher=C::seal_model(ready.channel().send_key(),0,Seq::<u8>::empty(),
        crate::length_dummy::dummy(crate::length_dummy::Role::Response,grant.body() as nat+10));
    let ghost wire=crate::effects::measured_prelude::dummy_epoch::response(ready,grant.body() as nat);
    proof {
        assert(wire.skip(4) =~= cipher);
        assert(wire==crate::effects::frame(cipher));
        assert(wire.take(wire.len() as int) =~= wire);
        assert(crate::effects::extension(owner.port().output(),owner.port().output()+wire,wire));
    }
    let a=match owner.answer(grant) {Ok(a)=>a,Err(c)=>return(End::RefusedOrWriteFailed,c)};
    if !read_receipt {return(End::StoppedBeforeReceipt,a.stop());}
    let ghost after=a.input();
    let (ok,closed)=a.receipt::<D>();
    proof {
        if ok {
            let ct=choose|ct:Seq<u8>| after==base+crate::effects::frame(ct) && 33<=ct.len()<=25+ready.limits().0
                && ready.channel().incoming(ct)==Some(crate::length_dummy::dummy(crate::length_dummy::Role::Request,(ct.len()-16) as nat));
            let request=crate::length_dummy::dummy(crate::length_dummy::Role::Request,(ct.len()-16) as nat);
            ready.channel().packet_operations(ct,request);
            assert(closed.input()==(base+crate::effects::frame(ct))+crate::effects::frame(D::digest(cipher)@));
        }
    }
    (if ok {End::ReceiptMatches} else {End::BadOrTruncatedReceipt},closed)
}
}

verus! {
pub enum Advance<'r,C:crate::noise_nk::Primitives,I:crate::effects::Io> {
    Waiting(Issued<'r,C,I>), Finished(usize,End,crate::bridge::Closed<I>),
}
/// A single actual scheduler write. Until the grant appears the application
/// port is returned unchanged and its privately held network object is untouched.
pub fn advance<'r,G:TrafficOracle,P:PublicProjection,H:Digest,C:crate::noise_nk::Primitives,
    I:crate::effects::Io,D:crate::effects::Hash>(
    source:&mut Source<'r,G,P,H>,board:&mut Board<'r>,owner:Issued<'r,C,I>,
    write:Transfer<usize>,read_receipt:bool,
)->(out:(Outcome,Advance<'r,C,I>)) where G::Reply:SecondReply
    requires old(source).core().valid(),fits(old(board).rows(),owner.seat()),owner.bound(),
    ensures final(source).core().valid(),fits(final(board).rows(),owner.seat()),
        outside(old(board).rows(),final(board).rows(),owner.seat().index()),
        ({
            let seat=owner.seat();let ctx=seat.owner().1;
            let prior=old(board).rows()[seat.index() as int].state;
            let position=final(source).core().position(scheduled_source::application_lane::Side::Server,ctx);
            let prefix=final(source).core().prefix(scheduled_source::application_lane::Side::Server,ctx);
            let fires=prior!=State::Issued && prior!=State::Stopped
                && (out.0 matches Outcome::Bytes(bytes) && bytes.len()>0)
                && position==scheduled_source::Position::Application(scheduled_source::application_lane::Stage::Writing(scheduled_source::application_frame::Phase::Response))
                && prefix.len()==4;
            match out.1 {
                Advance::Waiting(s)=>!fires && s==owner && final(board).rows()==old(board).rows(),
                Advance::Finished(n,end,closed)=>{
                    let port=owner.port();let ready=port.ready();
                    let cipher=C::seal_model(ready.channel().send_key(),0,Seq::empty(),
                        crate::length_dummy::dummy(crate::length_dummy::Role::Response,n as nat+10));
                    let receipt=crate::effects::frame(D::digest(cipher)@);
                    &&& fires && n<=61440 && scheduled_source::application_frame::header_has(prefix,(n+26) as usize)
                    &&& old(source).core().prefix(scheduled_source::application_lane::Side::Server,ctx).len()<4
                    &&& final(board).rows()[seat.index() as int].state==State::Issued
                    &&& closed.flushes()==if end==End::RefusedOrWriteFailed {port.flushes()} else {port.flushes().push(closed.output())}
                    &&& crate::effects::extension(port.output(),closed.output(),crate::effects::frame(cipher))
                    &&& end!=End::RefusedOrWriteFailed ==> n<=ready.limits().1 && cipher.len()==n+26
                        && prefix==crate::effects::frame(cipher).take(4) && closed.output()==port.output()+crate::effects::frame(cipher)
                    &&& end==End::StoppedBeforeReceipt ==> !read_receipt
                        && crate::effects::measured_prelude::dummy_epoch::admitted(ready,closed.input(),port.input())
                    &&& end==End::ReceiptMatches ==> read_receipt && exists|ct:Seq<u8>|
                        closed.input()==(port.input()+crate::effects::frame(ct))+receipt
                        && 33<=ct.len()<=25+ready.limits().0
                        && C::open_model(ready.channel().receive_key(),0,Seq::<u8>::empty(),ct)==
                           Some(crate::length_dummy::dummy(crate::length_dummy::Role::Request,(ct.len()-16) as nat))
                },
            }
        }),
{
    let (observed,permit)=source.write(board,owner.seat,write);
    match permit {
        None=>(observed,Advance::Waiting(owner)),
        Some(p)=>{
            let n=p.public_body();
            let (end,closed)=complete::<C,I,D>(owner,p,read_receipt);
            proof {
                if end!=End::RefusedOrWriteFailed {
                    let ready=owner.port().ready();
                    let ct=C::seal_model(ready.channel().send_key(),0,Seq::empty(),
                        crate::length_dummy::dummy(crate::length_dummy::Role::Response,n as nat+10));
                    assert(ct.len()==n+26);
                    assert(crate::effects::frame(ct).take(4) =~= crate::offer::word_bytes((n+26) as u32));
                }
            }
            (observed,Advance::Finished(n,end,closed))
        },
    }
}
}
