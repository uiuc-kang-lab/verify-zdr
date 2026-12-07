"""Compare source bodies after removing checked proof code and the named ghost outputs."""
import hashlib
import re
import runpy
from pathlib import Path

HERE = Path(__file__).resolve().parent
ERASE = runpy.run_path(str(HERE.parent / 'offer-verifier-queries/erasure.py'))
FUNCTIONS = {
    'attestation_acceptance': [('verify_observed','verify_observed',None)],
    'nitro_client': [('verify_claims_at','verify_claims_at_observed','attestation::verify_observed'),
        ('verify_claims','verify_claims_observed','verify_claims_at_observed'),
        ('verify_evidence','verify_evidence_observed','verify_claims_observed')],
    'client': [('approve','approve_observed','primitives.verify_evidence_observed')],
    'offer_qualification': [('verify_decoded','verify_decoded_observed','client::approve_observed')],
}


def callback_body(source,name):
    # The original method body starts on its declaration line. The shadow has
    # postconditions ending before an indented opening brace.
    head = re.search(r'\bfn '+name+r'\(',source)
    if head is None:
        raise ValueError('missing evidence callback '+name)
    start = source.index('{',head.end()) if name=='verify_evidence' else source.index('\n    {',head.end())+5
    return source[start:ERASE['block_end'](source,start)]


def erased(tokens):
    replace = ERASE['replace_tokens']
    replace(tokens,'let mut time:Ghost<u64>=Ghost(0);','')
    replace(tokens,'crate::nitro_client::Attested::<A,N>::','P::')
    for suffix in [',log,&mut time)',',log,time)',',now,log)']:
        replace(tokens,suffix,',now)' if suffix==',now,log)' else ')')
    for name in ['verify','verify_claims_at','verify_claims','verify_evidence','approve']:
        replace(tokens,name+'_observed',name)
    value = '''Accepted { state, key: offer.key, binding, deployment: offer.deployment,
        max_request: offer.max_request, max_response: offer.max_response, claims }'''
    replace(tokens,'let approved='+value+'; Some(approved)','Some('+value+')')
    return tokens


def check(lib, originals):
    hashes = {}
    for module, names in FUNCTIONS.items():
        after = lib.with_name(module+'.rs').read_text()
        for old, new, route in names:
            body = callback_body if old=='verify_evidence' else ERASE['body']
            before = ERASE['erase'](body(originals[module],old))
            watched = body(after,new)
            if route and len(re.findall(r'(?<!\w)' + re.escape(route) + r'\s*\(',watched))!=1:
                raise ValueError('missing unique caller route '+new+' -> '+route)
            after_tokens = ERASE['erase'](watched)
            if old!=new:
                after_tokens = erased(after_tokens)
            if before!=after_tokens:
                raise ValueError(f'changed executable body {module}::{old}\n{before}\n{after_tokens}')
            hashes[module+'::'+old] = hashlib.sha256('\n'.join(before).encode()).hexdigest()
    for name in ['parse_extensions','scalar_bytes']:
        old = originals['attestation_path']
        new = lib.with_name('attestation_path.rs').read_text()
        def helper(source):
            a = source.index('fn '+name+'(')
            body = source.index('\n{',a)+1
            return ERASE['erase'](source[body:ERASE['block_end'](source,body)])
        if helper(old)!=helper(new):
            raise ValueError('array-fill proof changed the executable '+name)
        hashes['attestation_path::'+name] = hashlib.sha256('\n'.join(helper(old)).encode()).hexdigest()
    return hashes
