use vstd::prelude::*;
use crate::{client,composition::Transport,effects,handshake::Crypto,nitro_client::{Attested,Authority,Initiator},
            noise_nk as nk,policy,forwarded_receipt::{self as origin,Bytes,Owner}};

verus! {
pub struct Seen {
    pub approval:client::Approval,pub offer:Bytes,pub second:Bytes,pub first:Bytes,pub secret:Bytes,pub ciphertext:Bytes,pub wire:Bytes,
}

// Counting directed bytes is an efficient external test for this fixed public request.
// The connection emits at most the challenge and first flight. The request emits
// at most its ciphertext followed by the receipt, preserving all short writes.
proof fn connect_cap<T:Transport>(base:Bytes,writes:Bytes,es:Seq<effects::Emission<T>>)
    requires 1<=es.len()<=2, es[0].bytes().len()==32,
        es.len()==2 ==> es[1].bytes().len()==48,effects::trace_of(base,writes,es),
    ensures writes.len()<=base.len()+88,
{
    if es.len()==2 {
        assert(es.drop_last().last()==es[0]);assert(es.last()==es[1]);
    } else {assert(es.last()==es[0]);}
    reveal_with_fuel(effects::framed,3);
}

proof fn receipt_length<T:Transport>(base:Bytes,writes:Bytes,es:Seq<effects::Emission<T>>,body:nat)
    requires es.len()<=2,effects::trace_of(base,writes,es),
        es.len()>0 ==> es[0].bytes().len()==25+body,
        es.len()==2 ==> es[1].bytes().len()==32,
    ensures (es.len()==2 && writes==base+effects::framed(es)) == (writes.len()==base.len()+body+65),
{
    if es.len()==2 {
        assert(es.drop_last().last()==es[0]);assert(es.last()==es[1]);
    } else if es.len()==1 {assert(es.last()==es[0]);}
    reveal_with_fuel(effects::framed,3);
    let all=effects::framed(es);
    let n=choose|n:int| 0<=n<=all.len() && writes==base+all.take(n);
    if writes.len()==base.len()+body+65 {
        assert(n==all.len());assert(all.take(n) =~= all);
    }
}

// The original reader/writer executes both flights and the application on one Io.
// The new capture is erased and points to the very Accepted consumed by finish.
pub fn exchange<A:Authority,P:nk::Primitives,N:Initiator<Handshake=nk::Handshake<P>>,I:effects::Io,D:effects::Hash>(
    provider:&mut Attested<A,N>,policy:policy::Policy,challenge:&[u8;32],offer:&mut[u8],
    io:&mut I,id:&[u8;8],body:&[u8],record:&mut[u8],encrypted:&mut[u8],
    incoming:&mut[u8],plaintext:&mut[u8])->(result:Ghost<Option<Seen>>)
    ensures result@.is_some()==(final(io).observed().len()==old(io).observed().len()+153+body.len()),
        result@ matches Some(r) ==> {
        &&& client::approval_matches::<Attested<A,N>>(policy,r.offer,challenge,r.approval)
        &&& r.first.len()==48 && r.first.take(32)==P::public_model(r.secret)
        &&& r.wire==effects::frame(D::digest(r.ciphertext)@) && r.wire.len()==36
        &&& final(io).observed().len()>=old(io).observed().len()+r.wire.len()
        &&& final(io).observed().skip((final(io).observed().len()-r.wire.len()) as int)==r.wire
        &&& final(io).received()==((old(io).received()+effects::frame(r.offer))
               +effects::frame(r.second))+effects::frame(r.ciphertext)
    },
{
    let mut capture=Ghost(None);
    let connection=effects::connect_recorded(io,provider,policy,challenge,offer,&mut capture);
    proof {
        if connection.events@.len()==2 { assert(connection.events@[1].permitted()); }
        connect_cap(old(io).observed(),io.observed(),connection.events@);
    }
    let session=match connection.result { Ok(c)=>c, Err(_)=>return Ghost(None) };
    let ghost (encoded,checked)=capture@.unwrap();
    let ghost auth=checked.approval();
    let ghost first=connection.events@[1].bytes();
    let ghost second=session.transport().transcript()[1];
    proof {client::accepted_binding::<Attested<A,N>>(policy,encoded,challenge,checked,first);
           client::accepted_first::<Attested<A,N>>(policy,encoded,challenge,checked,first);
           checked.recorded_stage();checked.state().recorded_source();}
    let ghost secret=checked.state().recorded_secret();
    proof { assert(first.take(32)==P::public_model(secret)); }
    let ghost base=io.observed();let ghost pre_read=io.received();
    let report=effects::request::<I,_,D>(io,session,id,body,record,encrypted,incoming,plaintext);
    proof {
        if report.events@.len()==2 {assert(report.events@[1].permitted());}
        receipt_length(base,io.observed(),report.events@,body.len() as nat);
    }
    let ghost seen;
    proof { seen=if report.events@.len()==2 && io.observed()==base+effects::framed(report.events@) {
        let n=choose|n:int| 26<=n<=incoming@.len() && io.received()==pre_read+effects::frame(incoming@.take(n))
            && report.events@[1].bytes()==D::digest(incoming@.take(n))@;
        let ct=incoming@.take(n);
        assert(io.received()==pre_read+effects::frame(ct));
        assert(report.events@[1].bytes()==D::digest(ct)@);
        let wire=effects::frame(report.events@[1].bytes());
        {
            assert(wire.len()==36);
            assert(effects::framed(report.events@)==effects::framed(report.events@.drop_last())+wire);
            assert(io.observed().skip((io.observed().len()-wire.len()) as int) =~= wire);
        }
        Some(Seen{approval:auth,offer:encoded,first,second,secret,ciphertext:ct,wire})
    } else { None }; }
    Ghost(seen)
}

pub proof fn source_origin<P:nk::Primitives>(seen:Seen,events:Seq<crate::packet_events::Event>,
        past:Seq<crate::packet_events::Event>,fd:spec_fn(Bytes)->Bytes)
    requires seen.first.take(32)==P::public_model(seen.secret),
        past.len()<events.len(),events.take(past.len() as int)==past,
        origin::observed(events,Owner{key:seen.approval.key@,binding:seen.approval.binding@},
                         seen.first,seen.ciphertext,seen.wire),
        crate::packet_events::counts(crate::packet_events::Query::Receipt,events,fd),
    ensures origin::frozen(past,Owner{key:seen.approval.key@,binding:seen.approval.binding@}).contains(P::public_model(seen.secret))
        || origin::later(events,past.len() as int),
{
    origin::terminal_origin(events,past,Owner{key:seen.approval.key@,binding:seen.approval.binding@},
                           seen.first,seen.ciphertext,seen.wire,fd);
}
}

verus! {
pub struct Trial {pub source:Option<Seen>,pub log:Seq<crate::packet_events::Event>}

pub open spec fn row(t:Trial)->origin::Row {
    match t.source {
        Some(r)=>origin::Row{credited:true,owner:Owner{key:r.approval.key@,binding:r.approval.binding@},events:t.log,first:r.first,ct:r.ciphertext,digest:r.wire},
        None=>origin::Row{credited:false,owner:Owner{key:Seq::empty(),binding:Seq::empty()},events:t.log,first:Seq::empty(),ct:Seq::empty(),digest:Seq::empty()},
    }
}

// The stopped source observation, finite stopped game, and literal scalar-to-public
// primitive must concern the same realization. None contributes zero without a fake event.
pub proof fn source_population<P:nk::Primitives>(owner:Owner,past:Seq<crate::packet_events::Event>,
        trials:spec_fn(nat)->Trial,fd:spec_fn(Bytes)->Bytes)
    requires crate::public_key_sampling::standard_quotient(|s:Bytes|P::public_model(s)),
    ensures ({
        let rows=|i:nat|row(trials(i));
        crate::forward_bank::tickets(|i:nat|rows(i).credited,crate::public_key_sampling::alphabet())
        <= 2*origin::frozen(past,owner).len() +
            crate::forward_bank::tickets(|i:nat|origin::exception(rows(i),owner,past,
                crate::forward_bank::drawn(|s:Bytes|P::public_model(s),i),fd),crate::public_key_sampling::alphabet())
    }),
{
    origin::offline_forwarder(|s:Bytes|P::public_model(s),owner,past,|i:nat|row(trials(i)),fd);
}
}
