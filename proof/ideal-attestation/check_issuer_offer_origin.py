#!/usr/bin/env python3
"""Replay the issuer-origin theorem, two prior CryptoVerif games and offline client fixture."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_public_context_bootstrap as public

packet = public.packet
HERE, ROOT = public.HERE, public.ROOT
ARTICLE = HERE/'issuer_offer_origin.rs'
VECTORS = HERE/'issuer_offer_origin_vectors.rs'
FIXTURE = HERE/'issuer_offer_origin_fixture.py'
PARENT = HERE/'public_context_bootstrap_evidence.json'
PIN = '6a89065d06600fa323c972e0381290e970903cc813c7dcb3d30ebf1651b8853d'
MONITOR = ROOT/'proof/binding-monitor/check.py'

def flags(w,v):
    args = public.flags(w,v)
    args[args.index('--crate-name')+1] = 'issuer_offer_origin'
    return args

def stage(w,parent=None):
    entry,_ = public.stage(w)
    if parent and public.joint.staged_sources(w)!=parent['staged_experiment_sha256']:
        raise ValueError('different staged bootstrap graph')
    target = entry.with_name(ARTICLE.name)
    shutil.copyfile(ARTICLE,target)
    with entry.open('a') as stream:
        stream.write('\ninclude!("issuer_offer_origin.rs");\n')
    return entry,target

def parents(v):
    public.parents(v)
    packet.checked(PARENT,PIN)
    p = json.loads(PARENT.read_bytes())
    for group in ('parents_sha256','inputs_sha256'):
        for n,h in p[group].items():
            packet.checked(ROOT/n,h)
    for n,h in p['tools_sha256'].items():
        packet.checked(v.parent/n,h)
    return p

def cv(w):
    spec = importlib.util.spec_from_file_location('issuer_origin_monitor',MONITOR)
    monitor = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(monitor)
    signed = monitor.signed
    (w/'games').mkdir()
    signed.OUT = signed.gate.OUT = monitor.OUT = w/'games'
    # The upstream checks pin the standard library and query text, including time arguments.
    return {'issuance':signed.model(),'joint_alarm':monitor.model(),
            'tool_sha256':signed.gate.digest(signed.TOOL),'default_cvl_sha256':signed.gate.digest(signed.LIB)}

def vectors(w,v):
    samples=w/'local-issuances'
    samples.mkdir()
    packet.capture(['python3',FIXTURE,samples],w)
    with tempfile.TemporaryDirectory(prefix='issuer-origin-fixture-',dir=os.getenv('ZDR_EXEC_TMP','/tmp')) as folder:
        binary=Path(folder)/'fixture'
        packet.capture(['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols','-L',f'dependency={w}',
            '-L',f'dependency={v.parent}','--extern',f'issuer_offer_origin={w}/libissuer_offer_origin.rlib',
            '--extern',f'confined_boundary={w}/libconfined_boundary.rlib','--extern',f'vstd={v.parent}/libvstd.rlib','--extern',f'query_driver={w}/libquery_driver.rlib',
            VECTORS,'-o',binary],w)
        _,out=packet.capture([binary,samples,FIXTURE],w)
    expected=['prior enrollment: approved','current: approved','equivalent reissue: approved','prior on repeated challenge: approved',
              'wrong key: refused','wrong limit: refused','signature: refused','stale: refused','issuer denial: no issued offer']
    if out.strip().splitlines()!=expected:
        raise ValueError('different local-issuer/client fixture\n'+out)
    return expected

CASES=(
    ('locate','ignore_distinct_limits','if j<self.before.len(){Incident::Prior(j)}else{Incident::Configuration}',
        'if j<self.before.len(){Incident::Prior(j)}else{Incident::Original}'),
    ('locate','prior_index_is_current','if j<self.before.len(){Incident::Prior(j)}else{Incident::Configuration}',
        'if j<self.before.len(){Incident::Prior(self.before.len() as int)}else{Incident::Configuration}'),
    ('locate','compare_identical_configuration','preimage::configuration_input(a.max_request,a.max_response),preimage::configuration_input(c.request,c.response)',
        'preimage::configuration_input(c.request,c.response),preimage::configuration_input(c.request,c.response)'),
    ('approved','audit_received_header_as_evidence','let ev=encoded.skip(176);','let ev=encoded.take(176);'),
    ('scan','associate_unrelated_leaf','n=Note{leaf:k,payload:e.payload@};','n=Note{leaf:Seq::empty(),payload:e.payload@};'),
    ('check','approve_sent_instead_of_received','&o.claim.challenge,received,first','&o.claim.challenge,&o.bytes,first'),
    ('check','omit_a_returned_issuance','ledger.history=Ghost(before.push(e));','ledger.history=Ghost(before);'),
    ('local_fresh','ignore_foreign_reservation_book','fresh_book(x.before,reserved),','true,'),
    ('counted','erase_unlinked_alarm','+bin::<A,N>(ts,Kind::Game)+bin::<A,N>(ts,Kind::Unlinked)',
        '+bin::<A,N>(ts,Kind::Game)'),
    ('counted','double_charge_game','+bin::<A,N>(ts,Kind::Game)+bin::<A,N>(ts,Kind::Unlinked)',
        '+2*bin::<A,N>(ts,Kind::Game)+bin::<A,N>(ts,Kind::Unlinked)'),
)
def controls(w,v,entry,target):
    results={}
    src=ARTICLE.read_text()
    for name,label,old,new in CASES:
        if src.count(old)!=1:
            raise ValueError('changed control anchor '+label)
        target.write_text(src.replace(old,new))
        try:
            rc,log=packet.capture([*flags(w,v),'--verify-only-module','issuer_offer_origin','--verify-function','*'+name,entry],w,ok=False)
        finally:
            target.write_text(src)
        error=re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied|requires not satisfied)$',log,re.M)
        if (not rc or not error or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log)
                or not re.search(re.escape(target.name)+r':\d+:\d+',log)
                or re.search(r'error\[E|resource limit|rlimit|timeout|timed out|internal error',log,re.I)):
            raise ValueError('unexpected semantic control '+label+'\n'+log)
        results[label]=error[1]
    return results

def finish(w,v,counts,driver):
    p=parents(v)
    if counts!=p['strict_addressed_prerequisites'] or driver!=p['strict_query_driver']:
        raise ValueError('changed compiled prerequisites')
    packet.checked(w/'query_driver.rs',p['staged_driver_sha256'])
    entry,target=stage(w/'issuer-final',p)
    count=packet.strict([*flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    live=vectors(w,v)
    negative=controls(w,v,entry,target)
    game=cv(w)
    return evidence(p,counts,driver,count,live,negative,game)


def evidence(p,counts,driver,count,live,negative,game):
    files=(Path(__file__).resolve(),ARTICLE,VECTORS,FIXTURE,Path(public.__file__),MONITOR,MONITOR.with_name('monitor.cv'),
           ROOT/'proof/signed-report/check.py',ROOT/'proof/signed-report/issuance.cv',ROOT/'proof/attested-receipt/check.py',
           *(ROOT/'tee/boundary/src'/n for n in ('client.rs','receipt_gate.rs','receipt_attempts.rs','nitro_client.rs',
             'signed_origin.rs','binding_monitor.rs','binding_game.rs','attestation_acceptance.rs','signed_fields.rs',
             'policy.rs','offer.rs','preimage.rs','attestation_path.rs','attestation_parser.rs','attestation_document.rs')))
    return {'parents_sha256':{str(PARENT.relative_to(ROOT)):PIN},'tools_sha256':p['tools_sha256'],
            'inputs_sha256':{str(f.relative_to(ROOT)):public.joint.private.sampling.sha(f) for f in files},
            'strict_addressed_prerequisites':counts,'strict_query_driver':driver,'strict_issuer_offer_origin':count,
            'semantic_controls':negative,'executed':live,'cryptoverif':game}

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    args=parser.parse_args()
    if not args.verus:parser.error('source scripts/env.sh or pass --verus')
    with tempfile.TemporaryDirectory(prefix='issuer-offer-origin-') as temp:
        w=Path(temp);v=args.verus.resolve();parents(v)
        receipt=finish(w,v,public.joint.dependencies(w,v),public.driver(w,v))
    print(json.dumps(receipt,indent=2,sort_keys=True))
