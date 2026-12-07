"""Add an erased successful-exchange witness to the original service body."""
import hashlib
import json
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SESSION = HERE.parent / 'attested-client-session'
PARENT = '56e248d91a24da4afd07a21d0522f7d3a3672d44babc4bfb23f06abc335a36a6'
session = runpy.run_path(str(SESSION / 'check.py'))
once = session['once']


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(work):
    receipt = SESSION / 'evidence.json'
    if sha(receipt) != PARENT:
        raise ValueError('different attested session')
    lib = session['stage'](work)
    for name, expected in json.loads(receipt.read_bytes())['staged_boundary_sha256'].items():
        if sha(lib.parent / name) != expected:
            raise ValueError('different attested-session module ' + name)
    return extend(lib)


def extend(lib):
    """Attach the checked service contract and proof to compatible session stages."""
    target = lib.with_name('duplex_response.rs')
    if target.exists():
        raise ValueError('duplex response module already registered')
    shutil.copyfile(HERE / 'response.rs', target)
    with lib.open('a') as out:
        out.write('\n#[cfg(verus_keep_ghost)]\npub mod duplex_response;\n')

    server = lib.with_name('server.rs')
    anchor = '/// Public projection linking the exact encoded offer'
    export = """pub proof fn offered_deployment<P:Primitives>(s:Started<P::Handshake>,nonce:&[u8;32],
        deployment:&[[u8;32];4],request:u32,response:u32,bytes:Seq<u8>)
        requires bound::<P>(s,nonce,deployment,request,response), s.encoded(bytes),
        ensures crate::duplex_response::wire_deployment(bytes,*deployment),
    {
        assert forall|i:int| 0<=i<4 implies #[trigger] deployment@[i]@==bytes.subrange(36+32*i,68+32*i) by {
            assert(i==0 || i==1 || i==2 || i==3);
        }
    }

"""
    server.write_text(once(server.read_text(), anchor, export + anchor))

    effects = lib.with_name('effects.rs')
    source = effects.read_text()
    anchor = '    ensures final(handler).ready(),permitted_trace(report.events@),'
    contract = """    ensures report.result is Ok ==> exists|e:crate::duplex_response::Exchange<ServerTransport<P>>|
        e.deployment==*deployment && report.events@.len()==3 && report.events@[2] is Encrypted
        && e.transport==report.events@[2]->Encrypted_before && e.response==report.events@[2]->Encrypted_plaintext
        && e.offer==report.events@[0].bytes() && e.response_cipher==report.events@[2].bytes()
        && #[trigger] crate::duplex_response::observed::<P,H>(e,
            old(handler),final(handler),maximum_response,old(io).observed(),final(io).observed(),old(io).received(),final(io).received()),
        final(handler).ready(),permitted_trace(report.events@),"""
    source = once(source, anchor, contract)
    anchor = '    Report {result:Ok(()),events:Ghost(events)}\n}'
    witness = """    proof {
        let (accepted,produced,completion)=choose|a:Seq<u8>,p:Seq<u8>,c:crate::Completion|
            before.incoming(incoming@.take(count as int))==Some(a)
            && crate::records::request_valid(a,maximum_request as usize)
            && handler.calls()==old(handler).calls().push((a.subrange(9,a.len() as int),p,c))
            && old(handler).allowed(a.subrange(9,a.len() as int),p,c)
            && composition::response_for(a,p,c,plaintext,maximum_response as usize);
        let e=crate::duplex_response::Exchange{transport:before,challenge,deployment:*deployment,offer:offer_bytes,
            request_cipher:incoming@.take(count as int),request:accepted,produced,completion,response:plaintext,
            response_cipher:ciphertext,receipt:digest@};
        server::offered_binding::<P>(offered,&challenge,deployment,maximum_request,maximum_response,offer_bytes);
        server::offered_deployment::<P>(offered,&challenge,deployment,maximum_request,maximum_response,offer_bytes);
        crate::duplex_response::three(offer_bytes,second@,ciphertext);
        crate::duplex_response::four(challenge@,before.transcript()[0],e.request_cipher,digest@);
        assert(events =~= seq![Emission::Public{kind:PublicKind::Offer,bytes:offer_bytes},
            Emission::Public{kind:PublicKind::Handshake,bytes:second@},
            Emission::Encrypted{before,ciphertext,plaintext}]);
        reveal_with_fuel(framed,4);
        assert(io.observed() =~= base+crate::duplex_response::pack(crate::duplex_response::to_client(e)));
        assert(io.received() =~= old(io).received()+crate::duplex_response::pack(crate::duplex_response::to_server(e)));
        assert(offer_bytes.skip(176) =~= offer_bytes.subrange(176,offer_bytes.len() as int));
        assert(crate::duplex_response::observed::<P,H>(e,old(handler),handler,maximum_response,
            base,io.observed(),old(io).received(),io.received()));
    }
"""
    effects.write_text(once(source, anchor, witness + anchor))
    return lib
