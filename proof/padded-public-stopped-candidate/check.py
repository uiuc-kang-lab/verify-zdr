"""Rebuild both public controllers and verify their common stopped application votes."""
import json
import os
from pathlib import Path
import re
import runpy
import tempfile

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent
RANK=PROOF/'padded-rank-joint-law/check.py'
CONTROLS = [
    ('decode_the_key_from_the_context_words', 'decoding', 'physical',
     'l::first(rows::width(p),y).unwrap()', 'l::first(rows::width(p),x).unwrap()'),
    ('suppress_success_publication', 'candidate', 'votes',
     'send::run::<N,D>(v.roster,v.setup,v.tape,v.fuel,p,u))', 'send::run::<N,D>(v.roster,v.setup,v.tape,0,p,u))'),
    ('replace_failed_history_with_silence', 'candidate', 'failed_history',
     'g::run(fail::hidden(v.boot.policy),env,proto.host,right.0,seq![],right.1)', 'Seq::empty()'),
    ('erase_real_failure_charge', 'candidate', 'votes',
     'copies*real_gap+boot::fee(ws,v.plan,real_failure,ballot)', 'copies*real_gap'),
    ('erase_dispatch_discrepancy', 'candidate', 'votes',
     '+d*copies*dispatch_gap}', '+0}'),
]

def check(work):
    rank=runpy.run_path(str(RANK))
    driver=rank['load']('boundary',rank['BOUNDARY_CHECK'])
    native=rank['load']('native',rank['ROSTER_BUILD'])
    verus=Path(os.environ['ZDR_VERUS']).resolve()
    identity=rank['tools_identity'](verus)
    sha=rank['sha']
    pins={}
    for name in ('padded-public-emission-policy','padded-public-exhaustion'):
        receipt=PROOF/name/'evidence.json'
        pins[str(receipt.relative_to(ROOT))]=sha(receipt)
        for path,digest in json.loads(receipt.read_bytes())['inputs_sha256'].items():
            if pins.setdefault(path,digest)!=digest:
                raise ValueError('conflicting source: '+path)
    def validate():
        for path,digest in pins.items():
            if sha(ROOT/path)!=digest:
                raise ValueError('changed input: '+path)
    validate()
    boundary,count=driver.boundary(work,verus)
    roster,closure=native.exports(work,boundary,verus)
    for path,digest in closure['inputs_sha256'].items():
        if pins.setdefault(path,digest)!=digest:
            raise ValueError('conflicting source: '+path)
    article=work/'article'
    article.mkdir()
    with native.checkout_reads() as reads:
        lib,paths=runpy.run_path(str(HERE/'stage.py'))['stage'](article,native.__dict__)
    for path in [*reads,*paths,Path(__file__).resolve()]:
        if path.is_file():
            pins.setdefault(str(path.relative_to(ROOT)),sha(path))
    validate()
    staged={str(p.relative_to(article)):sha(p) for p in article.rglob('*.rs')}
    flags=rank['flags'](verus,boundary,roster)
    good=driver.strict([*flags,'--no-cheating','--compile',lib],article)
    rejected=[]
    for label,module,func,old,new in CONTROLS:
        target=lib.with_name(module+'.rs')
        source=target.read_text()
        if source.count(old)!=1:
            raise ValueError('mutation anchor: '+label)
        target.write_text(source.replace(old,new))
        try:
            code,output=driver.run([*flags,'--verify-only-module',module,'--verify-function',func,lib],article)
        finally:
            target.write_text(source)
        error=re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)',output,re.M)
        if code!=1 or not error or re.search(r'^error\[E|resource limit|timed out|internal error',output,re.I|re.M):
            raise ValueError(label+'\n'+output[-4000:])
        rejected.append({'mutation':label,'function':module+'::'+func,'error':error[1]})
    validate()
    return {'verified':{'boundary':count,**closure['verified'],'stopped_candidate':good},'strict_flags':['--no-cheating','--compile'],
            'semantic_controls':rejected,'inputs_sha256':pins,'staged_sha256':staged,'toolchain':identity}

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp)),indent=2,sort_keys=True))
