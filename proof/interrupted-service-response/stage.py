"""Attach the recorded response attempt to the actual returning server source."""
import hashlib
import json
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = ROOT / 'proof/duplex-application-response'
PARENT_SHA = '8052fd3fd2b0220f0528ba232f84d5d2c22f0b79efb301946cd574d2fceee6d2'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def once(s, a, b):
    if s.count(a) != 1:
        raise ValueError('different source anchor: ' + a)
    return s.replace(a, b)


def stage(work):
    if sha(PARENT/'evidence.json') != PARENT_SHA:
        raise ValueError('different duplex article')
    lib = runpy.run_path(str(PARENT/'stage.py'))['stage'](work)
    receipt = json.loads((PARENT/'evidence.json').read_bytes())
    for name, expected in receipt['staged_modules_sha256'].items():
        if sha(lib.parent/name) != expected:
            raise ValueError('different duplex module '+name)
    return extend(lib)


def frame_contracts(s):
    for name, result in [('write_frame', 'result'), ('emit','report.result')]:
        start = s.index('fn '+name+'<')
        end = s.index('\n{',start)
        contract = s[start:end]
        new = once(contract, '    ensures ', '    ensures '+result+' is Err ==> final(io).flushed()==old(io).flushed() &&\n'
            '        (0<bytes.len()<=maximum && bytes.len()<=u32::MAX as usize ==> '
            +result+'==Err(Error::Io)),\n        ')
        s = s[:start] + new + s[end:]
    return s


PREPARE = """
    let ghost (accepted_input,produced_output,completion_kind)=choose|a:Seq<u8>,p:Seq<u8>,c:crate::Completion|
        before.incoming(incoming@.take(count as int))==Some(a)
        && crate::records::request_valid(a,maximum_request as usize)
        && handler.calls()==old(handler).calls().push((a.subrange(9,a.len() as int),p,c))
        && old(handler).allowed(a.subrange(9,a.len() as int),p,c)
        && composition::response_for(a,p,c,plaintext,maximum_response as usize);
    let ghost exchange=crate::duplex_response::Exchange{transport:before,challenge,deployment:*deployment,offer:offer_bytes,
        request_cipher:incoming@.take(count as int),request:accepted_input,produced:produced_output,completion:completion_kind,
        response:plaintext,response_cipher:ciphertext,receipt:P::digest(ciphertext)@};
    let ghost header_end=io.observed();
    let ghost request_end=io.received();
    proof {
        server::offered_binding::<P>(offered,&challenge,deployment,maximum_request,maximum_response,offer_bytes);
        server::offered_deployment::<P>(offered,&challenge,deployment,maximum_request,maximum_response,offer_bytes);
        crate::duplex_response::three(offer_bytes,second@,ciphertext);
        crate::duplex_response::four(challenge@,before.transcript()[0],exchange.request_cipher,exchange.receipt);
        assert(first@.take(first_len as int) =~= before.transcript()[0]);
        assert(offer_bytes.skip(176) =~= offer_bytes.subrange(176,offer_bytes.len() as int));
        assert(exchange.request.skip(9) =~= accepted_input.subrange(9,accepted_input.len() as int));
        assert(cut::sealed::<P,H>(exchange,old(handler),handler,maximum_response)) by { reveal(cut::sealed); }
        assert(request_end==((old(io).received()+frame(challenge@))+frame(before.transcript()[0]))+frame(exchange.request_cipher));
        assert(header_end==(base+frame(offer_bytes))+frame(second@));
        assert(io.flushed()==old(io).flushed().push(base+frame(offer_bytes)).push(header_end));
    }
"""


def witness(phase, written, received, result):
    return f"""
        let a=cut::Attempt{{exchange,written:{written},receipt_wire:{received},phase:{phase}}};
        assert(cut::attempted::<P,H>(a,old(handler),handler,maximum_response,
            base,io.observed(),old(io).received(),io.received(),old(io).flushed(),io.flushed(),{result})) by {{ reveal(cut::attempted); }}
        cut::publish::<P,H>(a,events,*deployment,old(handler),handler,maximum_response,
            base,io.observed(),old(io).received(),io.received(),old(io).flushed(),io.flushed(),{result});
"""


def extend(lib):
    """Add to a stage already containing the original duplex-response server."""
    if not lib.with_name('duplex_response.rs').exists():
        raise ValueError('stage duplex-application-response first')
    for source, destination in [('attempt.rs','interrupted_service_evidence.rs'),('wrapper.rs','interrupted_service_response.rs')]:
        target = lib.with_name(destination)
        if target.exists():
            raise ValueError('attempt module already registered')
        shutil.copyfile(HERE/source,target)
    with lib.open('a') as out:
        out.write('\n#[cfg(verus_keep_ghost)]\npub mod interrupted_service_evidence;\npub mod interrupted_service_response;\n')
    path = lib.with_name('effects.rs')
    source = frame_contracts(path.read_text())
    source = once(source, 'use crate::handshake::Crypto;', 'use crate::handshake::Crypto;\n#[cfg(verus_keep_ghost)]\nuse crate::interrupted_service_evidence as cut;')
    contract = '''    ensures report.events@.len()==3 ==> exists|a:cut::Attempt<ServerTransport<P>>|
        #[trigger] cut::recorded::<P,H>(a,report.events@,*deployment,old(handler),final(handler),maximum_response,
            old(io).observed(),final(io).observed(),old(io).received(),final(io).received(),old(io).flushed(),final(io).flushed(),report.result),
        '''
    site = '    ensures report.result is Ok ==> exists|e:crate::duplex_response::Exchange'
    source = once(source,site,contract+site.removeprefix('    ensures '))
    emit = '    let emitted=emit::<I,ServerTransport<P>>(io,&encrypted[..n],'
    source = once(source,emit,PREPARE+emit)
    site = '''    if let Err(e)=emitted.result { return Report {result:Err(e),events:Ghost(events)}; }
    let mut receipt=[0u8;32];'''
    stopped = witness('cut::Phase::WriteStopped','io.observed().skip(header_end.len() as int)','Seq::empty()','Err(e)')
    source = once(source,site,'''    if let Err(e)=emitted.result {
        proof {
            cut::actual_write(header_end,io.observed(),frame(ciphertext));
            assert(request_end+Seq::<u8>::empty() =~= request_end);
''' + stopped + '''        }
        return Report {result:Err(e),events:Ghost(events)};
    }
    let mut receipt=[0u8;32];''')
    read = 'let received=match read_frame(io,&mut receipt,32) { Ok(n)=>n,Err(e)=>return Report {result:Err(e),events:Ghost(events)} };'
    stopped = witness('cut::Phase::ReadStopped(e,receipt@)','frame(ciphertext)','io.received().skip(request_end.len() as int)','Err(e)')
    source = once(source,read,'''let received=match read_frame(io,&mut receipt,32) { Ok(n)=>n,Err(e)=>{
        proof {
            cut::actual_read(Err(e),request_end,io.received(),receipt@);
''' + stopped + '''        }
        return Report {result:Err(e),events:Ghost(events)}
    } };''')
    prefix = '''    proof {
        cut::actual_read(Ok(received),request_end,io.received(),receipt@);
        assert(io.received()==request_end+frame(receipt@.take(received as int)));
    }
'''
    test = '    if received!=32 || !crate::same_digest(&receipt,&digest) { return Report {result:Err(Error::Protocol),events:Ghost(events)}; }'
    bad = witness('cut::Phase::InvalidReceipt(receipt@.take(received as int))','frame(ciphertext)','frame(receipt@.take(received as int))','Err(Error::Protocol)')
    source = once(source,test,prefix + '    if received!=32 || !crate::same_digest(&receipt,&digest) {\n        proof {\n'
        + '            if received==32 { assert(receipt@.take(received as int) =~= receipt@); }\n' + bad
        + '        }\n        return Report {result:Err(Error::Protocol),events:Ghost(events)};\n    }')
    ok = witness('cut::Phase::Confirmed','frame(ciphertext)','frame(exchange.receipt)','Ok(())')
    site='    Report {result:Ok(()),events:Ghost(events)}\n}'
    source=once(source,site,'    proof {\n'+ok+'    }\n'+site)
    source=once(source,'    let mut receipt=[0u8;32];','''    proof {
        assert(frame(ciphertext).take(frame(ciphertext).len() as int) =~= frame(ciphertext));
        assert(prefix(frame(ciphertext),frame(ciphertext)));
        assert(io.observed()==header_end+frame(ciphertext));
        assert(io.flushed()==old(io).flushed().push(base+frame(offer_bytes)).push(header_end).push(io.observed()));
    }
    let mut receipt=[0u8;32];''')
    source=once(source,'cut::actual_read(Err(e),request_end,io.received(),receipt@);','''cut::actual_read(Err(e),request_end,io.received(),receipt@);
            assert(e==Error::Io || e==Error::Protocol);''')
    source=once(source,'if received==32 { assert(receipt@.take(received as int) =~= receipt@); }','''if received==32 { assert(receipt@.take(received as int) =~= receipt@); }
            assert(receipt@.take(received as int)!=exchange.receipt);''')
    head = source.index('pub fn serve<I:Io,')
    mark = source.index('    let ghost base=io.observed();',head)
    source = source[:mark] + '    hide(cut::recorded); hide(cut::attempted); hide(cut::sealed); hide(crate::duplex_response::observed);\n' + source[mark:]
    # The confirmed branch reuses the very same concrete exchange selected at
    # sealing. Transport/frame equalities turn its reference projection into
    # the parent's existing success judgment on the actual socket history.
    start = source.index('    proof {\n        let (accepted,produced,completion)=choose|a:',mark)
    end = source.index('    proof {\n' + ok,start)
    source = source[:start] + """    proof {
        crate::interrupted_service_evidence::reference::<P,H>(exchange,old(handler),handler,maximum_response,base,old(io).received());
        assert(events =~= seq![Emission::Public{kind:PublicKind::Offer,bytes:offer_bytes},
            Emission::Public{kind:PublicKind::Handshake,bytes:second@},Emission::Encrypted{before,ciphertext,plaintext}]);
        assert(io.observed() =~= base+crate::duplex_response::pack(crate::duplex_response::to_client(exchange)));
        assert(io.received() =~= old(io).received()+crate::duplex_response::pack(crate::duplex_response::to_server(exchange)));
        assert(crate::duplex_response::observed::<P,H>(exchange,old(handler),handler,maximum_response,
            base,io.observed(),old(io).received(),io.received()));
    }
""" + source[end:]
    source=once(source,'pub fn serve<I:Io,', '#[verifier::spinoff_prover]\n#[verifier::rlimit(180)]\npub fn serve<I:Io,')
    path.write_text(source)
    return lib
