// Corollary at the return of the actual observed connection invocation.
verus! {
pub fn connect_public<I:Io,P:client::Primitives>(io:&mut I,primitives:&mut P,expected:policy::Policy,
    nonce:&[u8;32],buffer:&mut[u8],offered:&mut Ghost<Option<Seq<u8>>>)
    ->(report:Report<Result<client::Established<ClientTransport<P>>,Error>,ClientTransport<P>>)
    ensures final(offered)@ matches Some(wire) ==> (client::publicly_rejected::<P>(wire,expected) ==> (
        report.result matches Err(Error::Protocol) && report.events@.len()==1
        && final(io).observed()==old(io).observed()+frame(nonce@)
        && final(io).received()==old(io).received()+frame(wire))),
{
    let mut cut=Ghost(client::ApprovalCut::AwaitOffer);
    let mut accepted_state=Ghost(None);
    let report=connect_observed(io,primitives,expected,nonce,buffer,&mut cut,offered,&mut accepted_state);
    proof {
        if let Some(wire)=offered@ {
            if client::publicly_rejected::<P>(wire,expected) {
                assert(!(cut@ is Approved));
            }
        }
    }
    report
}
}

verus! {
pub fn connect_nitro_public<I:Io,A:crate::nitro_client::Authority,N:crate::nitro_client::Initiator>(
    io:&mut I,p:&mut crate::nitro_client::Attested<A,N>,expected:policy::Policy,
    nonce:&[u8;32],buffer:&mut[u8],offered:&mut Ghost<Option<Seq<u8>>>,cut:&mut Ghost<client::ApprovalCut>)
    ->(report:Report<Result<client::Established<ClientTransport<crate::nitro_client::Attested<A,N>>>,Error>,
        ClientTransport<crate::nitro_client::Attested<A,N>>>)
    ensures final(offered)@ matches Some(wire) ==> (crate::public_nitro_structure::ruled_out(&old(p).authority,wire.skip(176)) ==> (
        report.result matches Err(Error::Protocol) && report.events@.len()==1
        && final(io).observed()==old(io).observed()+frame(nonce@)
        && final(io).received()==old(io).received()+frame(wire)
        && (crate::offer::valid(wire) && client::public_limits(wire)
            && client::public_configuration::<crate::nitro_client::Attested<A,N>>(wire) ==> final(cut)@ is Evidence))),
        final(offered)@ matches Some(wire) ==> ((!crate::public_nitro_structure::possible(wire.skip(176))
        || !(exists|k:Seq<u8>| crate::public_nitro_structure::signing_key(wire.skip(176),k))
        || !crate::public_nitro_structure::possible_names(wire.skip(176))
        || !crate::public_nitro_structure::possible_time(A::trust_root(),wire.skip(176),0,u64::MAX)) ==> (
        report.result matches Err(Error::Protocol) && report.events@.len()==1
        && final(io).observed()==old(io).observed()+frame(nonce@)
        && final(io).received()==old(io).received()+frame(wire)
        && (crate::offer::valid(wire) && client::public_limits(wire)
            && client::public_configuration::<crate::nitro_client::Attested<A,N>>(wire) ==> final(cut)@ is Evidence))),
{
    let mut accepted_state=Ghost(None);
    let report=connect_observed(io,p,expected,nonce,buffer,cut,offered,&mut accepted_state);
    proof {
        if let Some(wire)=offered@ {
            if !crate::public_nitro_structure::possible(wire.skip(176))
                || !(exists|k:Seq<u8>| crate::public_nitro_structure::signing_key(wire.skip(176),k))
                || !crate::public_nitro_structure::possible_names(wire.skip(176))
                || !crate::public_nitro_structure::possible_time(A::trust_root(),wire.skip(176),0,u64::MAX) {
                assert forall|c:client::Claims| !#[trigger] crate::nitro_client::authenticated::<A>(wire.skip(176),c) by {
                    if crate::nitro_client::authenticated::<A>(wire.skip(176),c) {
                        crate::public_nitro_structure::necessary::<A>(wire.skip(176),c);
                        crate::public_nitro_structure::authenticated_clock::<A>(wire.skip(176),c);
                        crate::public_nitro_structure::authenticated_names::<A>(wire.skip(176),c);
                        crate::public_nitro_structure::claims_have_signer::<A>(wire.skip(176),c);
                    }
                }
            }
        }
    }
    report
}
}

verus! {
pub fn connect_nitro_binding<I:Io,A:crate::nitro_client::Authority,N:crate::nitro_client::Initiator>(
    io:&mut I,p:&mut crate::nitro_client::Attested<A,N>,expected:policy::Policy,
    nonce:&[u8;32],buffer:&mut[u8],offered:&mut Ghost<Option<Seq<u8>>>,cut:&mut Ghost<client::ApprovalCut>)
    ->(report:Report<Result<client::Established<ClientTransport<crate::nitro_client::Attested<A,N>>>,Error>,
        ClientTransport<crate::nitro_client::Attested<A,N>>>)
    ensures final(offered)@ matches Some(wire) ==> (
        (!client::policy_outcome::<crate::nitro_client::Attested<A,N>>(wire,expected,nonce,false)
            ==> !(final(cut)@ is Policy))
        && (!client::policy_outcome::<crate::nitro_client::Attested<A,N>>(wire,expected,nonce,true) ==> (
            report.result matches Err(Error::Protocol) && report.events@.len()==1
            && final(io).observed()==old(io).observed()+frame(nonce@)
            && final(io).received()==old(io).received()+frame(wire)
            && !(final(cut)@ is Build || final(cut)@ is Initiate || final(cut)@ is Approved)))),
        final(offered)@ matches Some(wire) ==> (
        !crate::public_nitro_structure::carries(wire.skip(176),
            client::wire_binding::<crate::nitro_client::Attested<A,N>>(wire,nonce)) ==> (
        report.result matches Err(Error::Protocol) && report.events@.len()==1
        && final(io).observed()==old(io).observed()+frame(nonce@)
        && final(io).received()==old(io).received()+frame(wire)
        && !(final(cut)@ is Build || final(cut)@ is Initiate || final(cut)@ is Approved))),
{
    let mut accepted_state=Ghost(None);
    let report=connect_observed(io,p,expected,nonce,buffer,cut,offered,&mut accepted_state);
    proof {
        if let Some(wire)=offered@ {
            if cut@ is Build || cut@ is Initiate || cut@ is Approved {
                let b=client::wire_binding::<crate::nitro_client::Attested<A,N>>(wire,nonce);
                let c=choose|c:client::Claims| #[trigger] crate::nitro_client::authenticated::<A>(wire.skip(176),c)
                    && c.binding==b;
                crate::public_nitro_structure::claims_report::<A>(wire.skip(176),c);
            }
        }
    }
    report
}
}

verus! {
// Recover both endpoint byte streams on successful return from the offer
// actually read and the established transport's two-message transcript.
pub fn connect_transcript<I:Io,P:client::Primitives>(io:&mut I,p:&mut P,expected:policy::Policy,
    nonce:&[u8;32],buffer:&mut[u8],offered:&mut Ghost<Option<Seq<u8>>>)
    ->(report:Report<Result<client::Established<ClientTransport<P>>,Error>,ClientTransport<P>>)
    ensures report.result matches Ok(c) ==> (final(offered)@ matches Some(wire) && {
        let messages=c.transport().transcript();
        &&& messages.len()==2 && messages[0].len()==48 && messages[1].len()==48
        &&& client::approval_matches::<P>(expected,wire,nonce,c.approval())
        &&& final(io).observed()==(old(io).observed()+frame(nonce@))+frame(messages[0])
        &&& final(io).received()==(old(io).received()+frame(wire))+frame(messages[1])
    }),
{
    let mut cut=Ghost(client::ApprovalCut::AwaitOffer);
    let mut accepted_state=Ghost(None);
    let report=connect_observed(io,p,expected,nonce,buffer,&mut cut,offered,&mut accepted_state);
    proof {
        if report.result is Ok {
            assert(cut@ is Approved);
            assert(report.events@[1].permitted());
            assert(report.events@[1].bytes().len()==48);
        }
    }
    report
}
}

verus! {
pub fn connect_noise_first<I:Io,P:crate::noise_nk::Primitives,C:client::Primitives<Handshake=crate::noise_nk::Handshake<P>>>(
    io:&mut I,p:&mut C,expected:policy::Policy,nonce:&[u8;32],buffer:&mut[u8],
    offered:&mut Ghost<Option<Seq<u8>>>,source:&mut Ghost<Option<client::Accepted<C::Handshake>>>)
    ->(report:Report<Result<client::Established<ClientTransport<C>>,Error>,ClientTransport<C>>)
    ensures report.result matches Ok(c) ==> c.valid() && final(source)@ is Some,
        (final(source)@ is Some)==(report.events@.len()==2),
        final(source)@ matches Some(a) ==> (final(offered)@ matches Some(wire) && {
            let key=wire.subrange(4,36);
            let binding=client::wire_binding::<C>(wire,nonce);
            let secret=a.state().first_secret();
            let packet=report.events@[1].bytes();
            let base=old(io).observed()+frame(nonce@);
            let progress=final(io).observed().len() as int-base.len();
            let received=old(io).received()+frame(wire);
            let tail=final(io).received().skip(received.len() as int);
            &&& ((report.result is Ok)==(tail.len()==52 &&
                crate::noise_nk::reply_valid::<P>(key,binding@,secret,tail.skip(4))))
            &&& (report.result matches Ok(c) ==> {
                let keys=crate::noise_nk::client_keys::<P>(key,secret,tail.skip(4));
                &&& P::dh_model(secret,tail.skip(4).take(32)) is Some
                &&& !c.transport().failed() && !c.transport().send_used() && !c.transport().receive_used()
                &&& c.approval().max_request==offer::word(wire,164)
                &&& (c.transport().send_key(),c.transport().receive_key())==keys
            })
            &&& ((report.result==Err(Error::Io))==short_reply(tail))
            &&& (report.result is Ok || report.result==Err(Error::Io) || report.result==Err(Error::Protocol))
            &&& secret.len()==32 && P::dh_model(secret,key) is Some
            &&& 0<=progress<=52
            &&& (progress<=36 ==> final(io).observed()==base+
                (offer::word_bytes(48)+P::public_model(secret)).take(progress))
            &&& crate::noise_nk::first_packet::<P>(key,binding@,secret)==Some(packet)
            &&& extension(old(io).observed()+frame(nonce@),final(io).observed(),frame(packet))
            &&& (report.result is Ok || final(io).received()!=old(io).received()+frame(wire) ==>
                final(io).observed()==(old(io).observed()+frame(nonce@))+frame(packet))
        }),
{
    let mut cut=Ghost(client::ApprovalCut::AwaitOffer);
    let report=connect_observed(io,p,expected,nonce,buffer,&mut cut,offered,source);
    proof {
        if let Some(a)=source@ {
            let wire=offered@.unwrap();
            client::approved_noise_inputs::<C>(expected,wire,nonce,a,report.events@[1].bytes());
            a.state().first_origin();
            let received=old(io).received()+frame(wire);
            let tail=io.received().skip(received.len() as int);
            a.state().reply_origin(tail.skip(4));
            if let Ok(c)=&report.result {
                assert(tail =~= frame(c.transport().transcript()[1]));
            }
            let packet=report.events@[1].bytes();
            let base=old(io).observed()+frame(nonce@);
            let k=io.observed().len() as int-base.len();
            assert(io.observed()==base+frame(packet).take(k));
            if k<=36 {
                assert(frame(packet).take(k) =~= (offer::word_bytes(48)+packet.take(32)).take(k));
            }
        }
    }
    report
}
}

verus! {
// This class is evaluated only on bytes consumed after the approved offer.
pub open spec fn short_reply(s:Seq<u8>)->bool {
    s.len()<4 || (0<offer::word(s,0)<=48 && s.len()<4+offer::word(s,0))
}
pub proof fn complete_reply_frame(body:Seq<u8>)
    requires 0<body.len()<=48,
    ensures !short_reply(frame(body)),
{
    let n=body.len() as u32;
    assert(n>>24==0 && n>>16==0 && n>>8==0 && n as u8 as u32==n) by(bit_vector)
        requires n<=48;
    assert(offer::word(frame(body),0)==n);
}
}

verus! {
// Apply the established connection's key equation at the actual padded write.
// The body may be selected after the connection returns.
pub fn send_noise_request<I:Io,P:crate::noise_nk::Primitives>(io:&mut I,
    session:client::Established<crate::noise_nk::Channel<P>>,id:&[u8;8],body:&[u8],
    original:&mut[u8],scratch:&mut[u8],wire:&mut[u8],Ghost(inputs):Ghost<(Seq<u8>,Seq<u8>,Seq<u8>)>)
    ->(out:Result<client::PaddedAwaiting<P>,Error>)
    requires session.valid(),session.transport().send_key()==crate::noise_nk::client_keys::<P>(inputs.0,inputs.1,inputs.2).0,
    ensures final(io).received()==old(io).received(),
        !session.transport().failed() && !session.transport().send_used()
            ==> ((out!=Err(Error::Protocol))==(body.len()<=session.approval().max_request
            && old(original).len()==session.approval().max_request+9
            && old(scratch).len()==session.approval().max_request+13 && old(wire).len()==session.approval().max_request+33)),
        out matches Ok(next) ==> next.valid() && next.approval()==session.approval()
            && next.response_kind()==crate::operations::Kind::Response(*id)
            && !next.transport().failed() && next.transport().receive_used()==session.transport().receive_used()
            && next.transport().receive_key()==session.transport().receive_key(),
        out==Err(Error::Protocol) ==> final(io).observed()==old(io).observed(),
        out!=Err(Error::Protocol) ==> {
            let key=crate::noise_nk::client_keys::<P>(inputs.0,inputs.1,inputs.2).0;
            let plain=crate::operations::request_plain(crate::packet_game::request(id@,body@),session.approval().max_request);
            let packet=frame(P::seal_model(key,0,Seq::empty(),plain));
            &&& final(wire)@==packet && extension(old(io).observed(),final(io).observed(),packet)
            &&& (out is Ok ==> final(io).observed()==old(io).observed()+packet)
        },
{
    session.send_framed_request(io,id,body,original,scratch,wire)
}
}

verus! {
pub fn read_noise_response<I:Io,D:Hash,P:crate::noise_nk::Primitives>(io:&mut I,
    pending:client::PaddedAwaiting<P>,wire:&mut[u8],scratch:&mut[u8],dest:&mut[u8],
    Ghost(inputs):Ghost<(Seq<u8>,Seq<u8>,Seq<u8>)>,attempt:&mut Ghost<Option<bool>>)
    ->(out:client::ReadResult)
    requires pending.valid(),!pending.transport().failed(),!pending.transport().receive_used(),
        pending.transport().receive_key()==crate::noise_nk::client_keys::<P>(inputs.0,inputs.1,inputs.2).1,
    ensures ({
        let cap=pending.approval().max_response;
        let key=crate::noise_nk::client_keys::<P>(inputs.0,inputs.1,inputs.2).1;
        let received=final(io).received().len() as int-old(io).received().len();
        let frame_ready=old(wire).len()==cap+34 && received==cap+34;
        &&& (out is WrongCapacity)==(old(wire).len()!=cap+34)
        &&& (out is Stopped)==(old(wire).len()==cap+34 && received<cap+34)
        &&& (final(attempt)@ is Some)==(frame_ready
            && crate::operations::open_ready(pending.response_kind(),cap,final(wire)@,old(scratch).len() as nat,old(dest).len() as nat)
            && crate::operations::acceptable::<P>(pending.response_kind(),cap,key,final(wire)@))
        &&& (I::complete_by_count() ==> ((out is Delivered)==(final(io).observed().len()==old(io).observed().len()+36)))
        &&& (out is Delivered)==(final(attempt)@==Some(true))
        &&& (!(out is Delivered) ==> crate::operations::zero(final(dest)@))
        &&& crate::operations::zero(final(scratch)@)
        &&& (final(attempt)@ is None ==> final(io).observed()==old(io).observed())
        &&& extension(old(io).observed(),final(io).observed(),frame(D::digest(final(wire)@.skip(4))@))
        &&& (out matches client::ReadResult::Delivered(status,n) ==> {
            let m=final(dest)@.take(n as int);
            let raw=P::open_model(key,0,Seq::empty(),final(wire)@.skip(4)).unwrap();
            &&& n<=final(dest).len() && crate::operations::zero(final(dest)@.skip(n as int))
            &&& P::open_model(key,0,Seq::empty(),final(wire)@.skip(4))==Some(raw)
            &&& 4+n<=raw.len()
            &&& 256*(raw[2] as int)+raw[3] as int==n
            &&& m==raw.subrange(4,4+n as int) && m[9]==status
            &&& crate::records::response_valid(m,pending.request_id(),cap as usize)
            &&& final(io).observed()==old(io).observed()+frame(D::digest(final(wire)@.skip(4))@)
        })
    }),
{
    let out=pending.read_and_deliver::<I,D>(io,wire,scratch,dest,attempt);
    proof {
        let packet=frame(D::digest(wire@.skip(4))@);
        assert(packet.take(0) =~= Seq::<u8>::empty());
        if io.observed()==old(io).observed() {
            assert(io.observed()==old(io).observed()+packet.take(0));
            assert(extension(old(io).observed(),io.observed(),packet));
        }
        assert((out is Stopped)==(old(wire).len()==pending.approval().max_response+34
            && io.received().len()<old(io).received().len()+old(wire).len()));
    }
    out
}
}
