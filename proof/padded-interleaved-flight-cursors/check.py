"""Verify reached flight generation, the native fragment reader and the original roster reduction."""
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
    ('substitute_offer_for_first_flight','cursors','slots','if phase==1{f.first}','if phase==1{offer.offer}'),
    ('route_every_read_to_socket_zero','cursors','one','column(s.hidden[i],p)','column(s.hidden[0],p)'),
    ('leak_future_readiness_at_start','cursors','one','(Action::Start(_),m::Event::Launched(..))=>Reply::Started',
     '(Action::Start(_),m::Event::Launched(_,_,open))=>if open{Reply::Started}else{Reply::Denied}'),
    ('release_request_before_handshake_reads','cursors','one','Action::Submit(i,d,op) if ready(u,i,d)=>','Action::Submit(i,d,op)=>'),
    ('restart_resumed_flight_at_zero','source','fragment','f.fragment(socket,phase,offset,budget)','f.fragment(socket,phase,0,budget)'),
    ('use_a_future_sibling_byte','interleave','switch','b[4]==tag){Some(probe(0,1))','b[5]==tag){Some(probe(0,1))'),
    ('resume_another_socket','interleave','switch','b[4]==tag){Some(probe(0,1))','b[4]==tag){Some(probe(1,1))'),
]

def check(work):
    rank=runpy.run_path(str(RANK))
    driver=rank['load']('boundary',rank['BOUNDARY_CHECK'])
    native=rank['load']('native',rank['ROSTER_BUILD'])
    verus=Path(os.environ['ZDR_VERUS']).resolve()
    identity=rank['tools_identity'](verus)
    sha=rank['sha']
    pins={}
    for name in ('padded-interleaved-roster','padded-simulator-flights'):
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
        lib=runpy.run_path(str(HERE/'stage.py'))['stage'](article)
    for path in [*reads,Path(__file__).resolve()]:
        if path.is_file():
            pins.setdefault(str(path.relative_to(ROOT)),sha(path))
    validate()
    staged={p.name:sha(p) for p in article.glob('*.rs')}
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
    return {'verified':{'boundary':count,**closure['verified'],'cursor_roster':good},'strict_flags':['--no-cheating','--compile'],
            'semantic_controls':rejected,'inputs_sha256':pins,'staged_sha256':staged,'toolchain':identity}

if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp)),indent=2,sort_keys=True))
