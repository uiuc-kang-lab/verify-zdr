"""Rebuild the original candidate and verify the public policy and normalized execution law."""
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
    ('consult_private_plan_before_attempt','emission','public_step',
     'let wire=sender::packet(epochs,arm(decision));','let wire=sender::packet(epochs,sender::call(i::plan(z,u,input,act)));'),
    ('leak_future_launch_readiness_into_trace','emission','public_step',
     'own:s.own.push(decision),attempts','own:s.own.push(if u.seats.len()>0 && u.seats[0].phase is Ended{Move::Public}else{decision}),attempts'),
    ('always_emit_on_a_private_refusal','emission','request_fork','i::Plan::Request(i,op,_)=>Move::Send(request(i),op.is_some())',
     'i::Plan::Request(i,op,_)=>Move::Send(request(i),true)'),
    ('use_a_notice_before_it_returns','emission','observed','else if h.contains(observation(who,serial,code))','else if true'),
    ('erase_first_changed_turn','emission','immediate','if public!=candidate{Some(Divergence','if false{Some(Divergence'),
    ('discard_public_policy_loss','public_law','conditional','fee:orig.fee+d*law::scale(ws,v.plan)*loss','fee:orig.fee'),
    ('send_without_the_public_poll','public_native','Gate::attempt','else if self.seen && !self.responded','else if !self.responded'),
]

def check(work):
    rank=runpy.run_path(str(RANK))
    driver=rank['load']('boundary',rank['BOUNDARY_CHECK'])
    native=rank['load']('native',rank['ROSTER_BUILD'])
    verus=Path(os.environ['ZDR_VERUS']).resolve()
    identity=rank['tools_identity'](verus)
    sha=rank['sha']
    pins={}
    for name in ('padded-online-ideal-publication','padded-cancellation-observer'):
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
    return {'verified':{'boundary':count,**closure['verified'],'public_policy_application':good},'strict_flags':['--no-cheating','--compile'],
            'semantic_controls':rejected,'inputs_sha256':pins,'staged_sha256':staged,'toolchain':identity}

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp)),indent=2,sort_keys=True))
