
// Even on an ordinary error a stream write can expose a prefix.
pub open spec fn handshake_prefix(before:Seq<u8>, after:Seq<u8>, nonce:&[u8;32])->bool {
    ||| effects::extension(before,after,effects::frame(nonce@))
    ||| exists|first:Seq<u8>| first.len()==48
            && effects::extension(before,after,effects::frame(nonce@)+effects::frame(first))
}
proof fn unchanged(before:Seq<u8>,nonce:&[u8;32])
    ensures handshake_prefix(before,before,nonce),
{
    assert(before+effects::frame(nonce@).take(0) =~= before);
}

proof fn handshake_writes<T:Transport>(before:Seq<u8>,after:Seq<u8>,nonce:&[u8;32],es:Seq<effects::Emission<T>>)
    requires effects::permitted_trace(es),effects::trace_of(before,after,es),
        1<=es.len()<=2, es[0].bytes()==nonce@,
        es.len()==2 ==> es[1] is Public && es[1]->Public_kind==effects::PublicKind::Handshake,
    ensures handshake_prefix(before,after,nonce),
{
    reveal_with_fuel(effects::framed,3);
    if es.len()==1 {
        assert(es.drop_last() =~= Seq::<effects::Emission<T>>::empty());
        assert(es.last()==es[0]);
        assert(effects::framed(es) =~= effects::frame(nonce@));
    }else{
        let p=es.drop_last();
        assert(p.drop_last() =~= Seq::<effects::Emission<T>>::empty());
        assert(p.last()==es[0]);
        assert(es.last()==es[1] && es[1].permitted());
        assert(es[1].bytes().len()==48);
        assert(effects::framed(es) =~= effects::frame(nonce@)+effects::frame(es[1].bytes()));
    }
}

pub open spec fn after_approval<A:Authority,N:Initiator,D:Hash>(source:Origin<A>,start:Channel<A,N>,
    es:Seq<effects::Emission<Channel<A,N>>>, authority:&A,raw:Seq<u8>,nonce:&[u8;32],
    body:Seq<u8>,now:u64,queries:Seq<q::Query>,before:Seq<u8>,after:Seq<u8>)->bool {
    &&& source.authority==*authority && authentic::<A,N>(source,raw,nonce)
    &&& session_approval::<A,N>(source,nonce,now,queries)
    &&& start.session()==(handshake::Session{key:source.approved.key,binding:source.approved.binding})
    &&& start.transcript().len()==2 && start.endpoint()==handshake::Endpoint::Client
    &&& es.len()<=2 && effects::permitted_trace(es)
    &&& effects::trace_of((before+effects::frame(nonce@))+effects::frame(start.transcript()[0]),after,es)
    &&& es.len()>0 ==> es[0] is Encrypted && es[0]->Encrypted_before==start
        && records::request_valid(es[0]->Encrypted_plaintext,source.approved.max_request as usize)
        && es[0]->Encrypted_plaintext.subrange(1,9)==ID@ && es[0]->Encrypted_plaintext.skip(9)==body
    &&& es.len()==2 ==> es[1] is Public && es[1]->Public_kind==effects::PublicKind::Receipt && (
        exists|wire:Seq<u8>,reply:Seq<u8>,peer:Channel<A,N>|
            peer.session()==start.session() && peer.transcript()==start.transcript()
            && peer.incoming(wire)==Some(reply) && records::response_valid(reply,ID@,source.approved.max_response as usize)
            && es[1].bytes()==D::digest(wire)@)
}

pub open spec fn returning_writes<A:Authority,N:Initiator,D:Hash>(authority:&A,raw:Seq<u8>,nonce:&[u8;32],
    body:Seq<u8>,now:u64,queries:Seq<q::Query>,before:Seq<u8>,after:Seq<u8>)->bool {
    handshake_prefix(before,after,nonce) || (exists|source:Origin<A>,start:Channel<A,N>,es:Seq<effects::Emission<Channel<A,N>>>|
        #[trigger] after_approval::<A,N,D>(source,start,es,authority,raw,nonce,body,now,queries,before,after))
}
