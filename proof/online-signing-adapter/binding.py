"""Check the new routes and compare the ordinary control flow with the authenticated caller."""
import hashlib
from pathlib import Path
import re
import runpy

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
prior=runpy.run_path(str(ROOT/'proof/offer-verifier-queries/erasure.py'))
erase,token,replace,end=prior['erase'],prior['tokens'],prior['replace_tokens'],prior['block_end']
NAMES={
    'attestation_path':['verify_link','verify'],
    'attestation_acceptance':['signing_digest','authenticate_signature','verify'],
    'nitro_client':['verify_claims_at','verify_claims','verify_evidence'],
    'client':['approve'],
    'offer_qualification':['verify_decoded'],
}
ROUTES={
    ('attestation_path','verify_link'):{'crate::p384_signature::verify_online':1},
    ('attestation_path','verify'):{'verify_link_online':2},
    ('attestation_acceptance','signing_digest'):{'q::hash_input':1},
    ('attestation_acceptance','authenticate_signature'):{'signing_digest_online':1,'crate::p384_signature::verify_online':1},
    ('attestation_acceptance','verify'):{'path::verify_online':1,'authenticate_signature_online':1},
    ('nitro_client','verify_claims_at'):{'attestation::verify_online':1},
    ('nitro_client','verify_claims'):{'verify_claims_at_online':1},
    ('nitro_client','verify_evidence'):{'verify_claims_online':1},
    ('client','approve'):{'primitives.verify_evidence_online':1},
    ('offer_qualification','verify_decoded'):{'client::approve_online':1},
}


def body(text,name,indented=False):
    heads=list(re.finditer(r'\bfn\s+'+name+r'\s*[(<]',text))
    if len(heads)!=1:
        raise ValueError('ambiguous function '+name)
    marker='\n    {' if indented else '\n{'
    start=text.index(marker,heads[0].end())+len(marker)-1
    return text[start:end(text,start)]


def route(text,callee,count):
    if len(re.findall(r'(?<!\w)'+re.escape(callee)+r'\s*\(',text))!=count:
        raise ValueError('wrong online route for '+callee)


def ordinary(candidate):
    # These two data-lifetime changes are intentional. The parent slice and
    # returned COSE Vec are checked at the exact caller arguments below.
    literal='&child[cp.certificate.tbs.start..cp.certificate.tbs.end]'
    replace(candidate,'let bytes='+literal+'; let digest=match q::hash_input(p,bytes,&mut raw)',
        'let digest=match q::hash_input(p,'+literal+',&mut raw)')
    replace(candidate,'Ok((digest,signed))','Ok(digest)')
    replace(candidate,'let (digest,bytes)=match signing_digest_online','let digest=match signing_digest_online')
    replace(candidate,'&cp.signature,bytes,raw,Ghost(false),log,port)','&cp.signature,raw,Ghost(false),log,port)')
    replace(candidate,'signature,&bytes,raw,Ghost(true),log,port)','signature,raw,Ghost(true),log,port)')
    replace(candidate,',port)',')')
    for name in sorted({n for names in NAMES.values() for n in names}):
        replace(candidate,name+'_online',name+'_observed')
    return candidate


def compare(label,expected,actual,result):
    if expected!=actual:
        raise ValueError('different executable body '+label+'\n'+str(expected)+'\n'+str(actual))
    result[label]=hashlib.sha256('\n'.join(expected).encode()).hexdigest()


def check(lib):
    result={}
    for module,names in NAMES.items():
        text=lib.with_name(module+'.rs').read_text()
        for name in names:
            observed=body(text,name+'_observed',name=='verify_evidence')
            online=body(text,name+'_online',name=='verify_evidence')
            for callee,n in ROUTES[module,name].items():
                route(online,callee,n)
            compare(module+'::'+name,erase(observed),ordinary(erase(online)),result)
    text=lib.with_name('p384_signature.rs').read_text()
    dispatch=erase(body(text,'dispatch_online'))
    # The only replaced production operation is the native boolean call itself.
    replace(dispatch,'port.submit(point,raw,signature,cose)','p.verify_signature(point,digest,signature)')
    compare('p384_signature::verify',erase(body(text,'verify')),dispatch,result)
    wrapped=erase(body(text,'verify_online'))
    compare('p384_signature::verify_online',token('{let answer=dispatch_online(port,point,bytes,signature,cose);answer}'),wrapped,result)
    text=lib.with_name('online_signing_adapter.rs').read_text()
    compare('Port::send',token('{let key=self.keys.normalize(point);self.oracle.send_check_raw(&key,raw,sig);}'),
        erase(body(text,'send',True)),result)
    compare('Port::submit',token('{self.send(point,raw,sig,cose);self.oracle.receive_check_raw()}'),
        erase(body(text,'submit',True)),result)
    return result
