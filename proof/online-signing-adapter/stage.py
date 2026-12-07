"""Patch only the observed source calls in an authenticated #356 proof staging."""
import hashlib
import json
from pathlib import Path
import re
import runpy
import shutil

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = ROOT/'proof/client-approval-query-origin'
PRIOR = 'b0d17074a17f713dfdb5c179b3fab44c72704dc53e1090925c61940c1c8e61e5'
COPIES = runpy.run_path(str(PARENT/'overlays.py'))
once, function = COPIES['once'], COPIES['function']
PORT = 'port:&mut online::Port<K,O>'
GENERIC = ',K:online::Normalizer,O:online::RawOracle'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def attach(lib,module,functions):
    with lib.with_name(module+'.rs').open('a') as file:
        file.write('\nuse crate::online_signing_adapter as online;\nverus! {\n')
        file.write('\n\n'.join(functions)+'\n}\n')


def threaded(source, name, authority='p', ty='P'):
    # Add type parameters and one mutable port, preserving the original return
    # conditions and all scalar/path/CBOR/policy guards.
    source = once(source,'fn '+name+'_observed<','fn '+name+'_online<')
    index=source.index('>(')
    source=source[:index]+GENERIC+source[index:]
    match=re.search(r'\)(\s*->\s*\(\w+:)',source)
    if not match:
        raise ValueError('missing return type '+name)
    source=source[:match.start()]+','+PORT+source[match.start():]
    req='old(port).joined(old(log)@),online::aligned::<'+ty+',K,O>('+authority+'),'
    if '    requires ' in source:
        source=once(source,'    requires ','    requires '+req+'\n        ')
    else:
        source=once(source,'    ensures ','    requires '+req+'\n    ensures ')
    return once(source,'    ensures ','    ensures final(port).base==old(port).base,final(port).joined(final(log)@),\n        ')


def path(lib):
    text=lib.with_name('attestation_path.rs').read_text()
    link=threaded(function(text,'fn verify_link_observed<'),'verify_link')
    link=once(link,'    requires ','    requires old(log)@.len()<16,\n        ')
    link=once(link,'    let ok=crate::p384_signature::',
        '    proof {crate::offer_query_budget::certificate_limit(child@,*cp); reveal(certificate_profile);}\n    let ok=crate::p384_signature::')
    literal='&child[cp.certificate.tbs.start..cp.certificate.tbs.end]'
    link=once(link,'    let digest=match q::hash_input(p,'+literal+',&mut raw)',
        '    let bytes='+literal+';\n    let digest=match q::hash_input(p,bytes,&mut raw)')
    link=once(link,'verify_observed(p,&parent[pp.point.content+1..pp.point.end],&digest,&cp.signature,raw,Ghost(false),log)',
        'verify_online(p,&parent[pp.point.content+1..pp.point.end],&digest,&cp.signature,bytes,raw,Ghost(false),log,port)')
    chain=threaded(function(text,'pub fn verify_observed<'),'verify')
    chain=once(chain,'        invariant 0<chain', '        invariant port.base==old(port).base,port.joined(log@),online::aligned::<P,K,O>(p),\n            0<chain')
    for args in ['chain[i-1],&profiles[i-1],chain[i],&cp','chain[last],&profiles[last],leaf_der,&lp']:
        chain=once(chain,'verify_link_observed(p,'+args+',log)','verify_link_online(p,'+args+',log,port)')
    attach(lib,'attestation_path',[link,chain])


def acceptance(lib):
    text=lib.with_name('attestation_acceptance.rs').read_text()
    # Keep the allocated Sig_structure alive through the public callback. Move
    # the existing Vec out of the helper instead of rebuilding/re-hashing it.
    digest=function(text,'fn signing_digest_observed<').replace('signing_digest_observed','signing_digest_online')
    digest=once(digest,'Result<[u8;48],Rejection>','Result<([u8;48],alloc::vec::Vec<u8>),Rejection>')
    digest=once(digest,'Ok(d)=>d==','Ok((d,bytes))=>bytes@==final(raw)@ && d==')
    digest=once(digest,'    Ok(digest)','    Ok((digest,signed))')
    auth=threaded(function(text,'fn authenticate_signature_observed<'),'authenticate_signature')
    auth=once(auth,'    requires ','    requires crate::p384_signature::point_encoding(point@),old(log)@.len()<=16,document::signing_bytes(protected@,payload@).len()<=16297,\n        ')
    auth=once(auth,'let digest=match signing_digest_observed','let (digest,bytes)=match signing_digest_online')
    auth=once(auth,'verify_observed(p,point,&digest,signature,raw,Ghost(true),log)',
        'verify_online(p,point,&digest,signature,&bytes,raw,Ghost(true),log,port)')
    accept=threaded(function(text,'pub fn verify_observed<'),'verify')
    accept=once(accept,'    if let Err(error)=authenticate_signature_observed',        '    proof {crate::offer_query_budget::report_limit(bytes@,e); crate::client_cose_signature::canonical(e.protected@,e.payload@);}\n'
        +'    if let Err(error)=authenticate_signature_observed')
    accept=once(accept,'path::verify_observed(p,root,v.certificate,&v.cabundle,now,log,&mut used)',
        'path::verify_online(p,root,v.certificate,&v.cabundle,now,log,&mut used,port)')
    accept=once(accept,'authenticate_signature_observed(p,key.point(),e.protected,e.payload,e.signature,log)',
        'authenticate_signature_online(p,key.point(),e.protected,e.payload,e.signature,log,port)')
    auth=once(auth,'fn authenticate_signature_online<','pub fn authenticate_signature_online<')
    attach(lib,'attestation_acceptance',[digest,auth,accept])


def clients(lib):
    text=lib.with_name('nitro_client.rs').read_text()
    at=threaded(function(text,'pub fn verify_claims_at_observed<'),'verify_claims_at','a','A')
    at=once(at,'attestation::verify_observed(a,root,bytes,now,log)','attestation::verify_online(a,root,bytes,now,log,port)')
    clock=threaded(function(text,'pub fn verify_claims_observed<'),'verify_claims','a','A')
    clock=once(clock,'verify_claims_at_observed(a,a.root(),bytes,now,log)','verify_claims_at_online(a,a.root(),bytes,now,log,port)')
    start=text.index('    pub fn verify_evidence_observed(')
    end=text.index('\n    }\n}',start)+6
    callback=text[start:end]
    callback=once(callback,'fn verify_evidence_observed(', 'fn verify_evidence_observed<>(')
    callback=threaded(callback,'verify_evidence','&old(self).authority','A').replace('<,K:','<K:')
    callback=once(callback,'verify_claims_observed(&self.authority,bytes,log,time)','verify_claims_online(&self.authority,bytes,log,time,port)')
    attach(lib,'nitro_client',[at,clock,'impl<A:Authority,N:Initiator> Attested<A,N> {\n'+callback+'\n}'])

    text=lib.with_name('client.rs').read_text()
    approve=threaded(function(text,'pub fn approve_observed<'),'approve','&old(primitives).authority','A')
    approve=once(approve,'verify_evidence_observed(offer.evidence,log,time)','verify_evidence_online(offer.evidence,log,time,port)')
    attach(lib,'client',[approve])

    text=lib.with_name('offer_qualification.rs').read_text()
    helper=threaded(function(text,'pub fn verify_decoded_observed<'),'verify_decoded','&authority','AtTime<P>')
    call='&mut verifier, expected, &challenge, raw_offer, local_first,log,&mut time'
    helper=once(helper,'client::approve_observed('+call+')','client::approve_online('+call+',port)')
    attach(lib,'offer_qualification',[helper])

def stage(work):
    if sha(PARENT/'evidence.json')!=PRIOR:
        raise ValueError('changed #356 source projection')
    prior=json.loads((PARENT/'evidence.json').read_bytes())
    for name,value in (prior['parents_sha256'] | prior['inputs_sha256']).items():
        if sha(ROOT/name)!=value:
            raise ValueError('different prior input '+name)
    parent=runpy.run_path(str(PARENT/'check.py'))
    lib=parent['stage'](work)
    for name,value in prior['staged_modules_sha256'].items():
        if sha(lib.with_name(name+'.rs'))!=value:
            raise ValueError('different prior stage '+name)
    shutil.copyfile(HERE/'adapter.rs',lib.with_name('online_signing_adapter.rs'))
    with lib.open('a') as file:
        file.write('\npub mod online_signing_adapter;\n')
    with lib.with_name('p384_signature.rs').open('a') as file:
        file.write('\n'+(HERE/'scalars.rs').read_text())
    path(lib)
    acceptance(lib)
    clients(lib)
    return lib
