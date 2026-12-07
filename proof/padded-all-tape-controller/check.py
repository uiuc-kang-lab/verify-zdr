"""Verify the protected retry bank, one public controller, and its original-tape bound."""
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
CONTROLS=[
    ('discard_earlier_accepted_handles','handles','prepare',
     'return Bank{entries};','return Bank{entries:Vec::new()};'),
    ('select_from_wrong_lane','handles','picked',
     'seq![decoding::pick(p,x,y)]+prefix(ws,t,i+1)','seq![decoding::pick(p,y,x)]+prefix(ws,t,i+1)'),
    ('invent_an_offer_on_a_missing_lane','handles','missing',
     'history:stopped::History{offer:None','history:stopped::History{offer:Some(seq![])'),
    ('consult_hidden_exhaustion_before_start','all_tapes','same_driver',
     'p::start(z,tape),policy,fuel)\n}', 'p::start(z,tape),policy,if ex::passed(h::laws(s),draws,0){fuel}else{0})\n}'),
    ('advance_past_first_differing_lane','all_tapes','at_boundary',
     'Some(i) && i>=n {(s,fuel)}','Some(i) && i>n {(s,fuel)}'),
]

def check(work):
    rank=runpy.run_path(str(RANK))
    driver=rank['load']('boundary',rank['BOUNDARY_CHECK'])
    native=rank['load']('native',rank['ROSTER_BUILD'])
    verus=Path(os.environ['ZDR_VERUS']).resolve()
    identity=rank['tools_identity'](verus)
    sha=rank['sha']
    pins={}
    for name in ('padded-public-emission-policy','padded-public-stopped-candidate'):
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
    return {'verified':{'boundary':count,**closure['verified'],'all_tape_controller':good},'strict_flags':['--no-cheating','--compile'],
            'semantic_controls':rejected,'inputs_sha256':pins,'staged_sha256':staged,'toolchain':identity}

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp)),indent=2,sort_keys=True))
