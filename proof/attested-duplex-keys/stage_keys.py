"""Interpret the attested stream/receipt theorem on two genuine Noise endpoints."""
import hashlib
import json
from pathlib import Path
import shutil
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'approved-issuer-transport'))
from stage import once, stage


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def prepare(duplex,registered,work):
    pins=json.loads((HERE.parent/'duplex-application-response/evidence.json').read_bytes())['staged_modules_sha256']
    if any(sha(duplex/n)!=v for n,v in pins.items()):
        raise ValueError('different attested duplex source')
    shutil.copytree(duplex,work)
    # This is the parser in the revised ARM64 client, including its break-terminated outer document.
    for filename in ('attestation_document.rs', 'signed_fields.rs'):
        shutil.copyfile(HERE.parents[1]/'tee/boundary/src'/filename,work/filename)
    with tempfile.TemporaryDirectory() as scratch:
        p=Path(scratch)
        stage(registered,p)
        for name in ('noise_nk.rs','composition.rs','handshake.rs','freshness.rs'):
            shutil.copyfile(p/name,work/name)
    def rewrite(n,changes):
        path=work/(n+'.rs')
        s=path.read_text()
        for old,new in changes:
            s=once(s,old,new)
        path.write_text(s)
    rewrite('client',[
        ('Some(c) => c.valid() && c.approval()==self.approval()', 'Some(c) => H::unused_transport(c.transport()) && c.valid() && c.approval()==self.approval()'),
        ('Ok((a,n))=>a.valid() && a.approval()==self.approval()', '''Ok((a,n))=>a.valid() && (self.transport().independent_receiver() ==>
            forall|ct:Seq<u8>| #[trigger] a.transport().incoming(ct)==self.transport().incoming(ct)) && a.approval()==self.approval()''')])
    rewrite('server',[('Some((t,q,r))=>t.session()==self.session()', 'Some((t,q,r))=>H::unused_transport(t) && t.session()==self.session()')])
    rewrite('effects',[
        ('Ok(c)=>c.valid() && exists|encoded:Seq<u8>|','Ok(c)=>P::Handshake::unused_transport(c.transport()) && c.valid() && exists|encoded:Seq<u8>|'),
        ('&& code==final(plaintext)@[9]\n','''&& code==final(plaintext)@[9]
            && (session.transport().independent_receiver() ==>
                session.transport().incoming(final(incoming)@.take(n+16))==Some(final(plaintext)@.take(n as int)))
''')])
    rewrite('attested_client_session',[
        ('use crate::client::Primitives;', 'use crate::client::Primitives;\nuse crate::handshake::Crypto;'),
        ('&&& authentic::<A,N>(h.origin,raw,nonce)', '''&&& authentic::<A,N>(h.origin,raw,nonce)
    &&& N::Handshake::unused_transport(start)
    &&& (start.independent_receiver() ==> start.incoming(h.encrypted_response)==Some(h.response))'''),
        ('&&& c.state.valid() && c.state.approval()', '&&& N::Handshake::unused_transport(start) && c.state.valid() && c.state.approval()')])
    rewrite('duplex_response',[
        ('&&& t.endpoint()==handshake::Endpoint::Server', '&&& <P::Handshake as handshake::Crypto>::unused_transport(t)\n    &&& t.endpoint()==handshake::Endpoint::Server'),
        ('pub proof fn completed<A:Authority,N:Initiator,D:Hash,P:server::Primitives,H:Handler>', '''pub proof fn completed<A:Authority,K:crate::noise_nk::Primitives,N:Initiator<Handshake=crate::noise_nk::Handshake<K>>,D:Hash,
    P:server::Primitives<Handshake=crate::noise_nk::Handshake<K>>,H:Handler>'''),
        ('''        handshake::matching(h.send,e.transport) ==> compatible(h.send,e.transport,e.request_cipher),
        handshake::matching(h.receive,e.transport) ==> compatible(e.transport,h.receive,e.response_cipher),''','''        crate::noise_nk::dh_agreement::<K>(),
        forall|k:Seq<u8>,m:Seq<u8>| k.len()==32 && m.len()<=65519 ==>
            #[trigger] K::open_model(k,0,Seq::empty(),K::seal_model(k,0,Seq::empty(),m))==Some(m),'''),
        ('    assert(e.transport.incoming(e.request_cipher)==Some(h.request));',
         (HERE/'agree.rs.in').read_text()+'    assert(e.transport.incoming(e.request_cipher)==Some(h.request));')])
    return work/'lib.rs'
