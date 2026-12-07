"""Qualify the source-extracted padded handshake path with the pinned issuer and Noise exports."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
ROOT = PROOF.parent
SERVICE = PROOF/'padded-arm64/service.in'
STAGE = PROOF/'padded-approved-session/stage.py'
spec = importlib.util.spec_from_file_location('endpoint_stage', STAGE)
stage = importlib.util.module_from_spec(spec)
spec.loader.exec_module(stage)


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def once(text, before, after):
    if text.count(before) != 1:
        raise ValueError(before)
    return text.replace(before, after)


def extract():
    raw = SERVICE.read_text().split('    let (q,r)=(q as usize,r as usize);')[0]
    preamble = """    let deployment=[identity.executable,identity.model,identity.tokenizer,identity.configuration];
    let mut primitives=server_primitives(provider,resolver).map_err(failed)?;
    let mut io=Checked::new(StreamIo(stream));
    let protocol_error=||effect_failed(effects::Error::Protocol);
"""
    if not raw.startswith(preamble):
        raise ValueError('changed native primitive or deployment setup')
    text = raw[len(preamble):]
    text = once(text, '    let (q,r)=(CHANNEL.max_request_bytes,CHANNEL.max_response_bytes);\n', '')
    text = text.replace('&mut io,', 'io,').replace('&mut primitives,', 'primitives,')
    text = once(text, '&nonce,&deployment,q,r', '&nonce,deployment,q,r')
    text = once(text, 'confined_boundary::server::', 'server::')
    text = once(text, 'confined_boundary::issued::', 'issued::')
    text = once(text, 'MAX_OFFER_BYTES', 'max_offer')
    text = text.replace('return Err(protocol_error());', 'return None;')
    text = text.replace('.ok_or_else(protocol_error)?','?')
    for array, length in [('nonce',32),('first',48)]:
        old=f'effects::read_frame(io,&mut {array},{length}).map_err(effect_failed)?'
        new=f'(match effects::read_frame(io,&mut {array},{length}) {{Ok(n)=>n,Err(_)=>return None}})'
        text = once(text, old, new)
        statement=new+f'!={length} {{return None;}}'
        text = once(text, statement, statement+f'\n    proof {{assert({array}@.take({length}) =~= {array}@);}}')
    for array, maximum in [('offer','max_offer'),('second','48')]:
        call=f'effects::write_frame(io,&{array},{maximum})'
        text=once(text, call+'.map_err(effect_failed)?;', 'if '+call+'.is_err() {return None;}')
    return once(text,'    let mut first=', '''    proof {
        assert(offer@.subrange(0,offer.len() as int) =~= offer@);
        server::offered_binding::<S>(started,&nonce,deployment,q,r,offer@);
        server::wire_fields::<S>(started,&nonce,deployment,q,r,offer@);
    }
    let mut first=''')


def check(exports, work):
    issued=PROOF/'padded-issued-session/issued.rs'
    receipt=issued.with_name('evidence.json')
    for name,want in json.loads(receipt.read_bytes())['inputs_sha256'].items():
        if digest(ROOT/name)!=want:
            raise ValueError(name)
    lower=PROOF/'padded-packet-submission/evidence.json'
    pins=json.loads(lower.read_bytes())
    verus=Path(os.environ['ZDR_VERUS']).resolve()
    for folder,key in [(exports,'confined_boundary_exports'),(verus.parent,'tools_sha256')]:
        for name,want in pins[key].items():
            if digest(folder/name)!=want:
                raise ValueError(name)
    article=HERE/'startup.rs'
    fields=HERE/'fields.rs'
    lib=stage.stage(work,server_extension=fields,extra_modules=[issued,article])
    target=lib.with_name('startup.rs')
    source=once(article.read_text(),'    // CHECKED_SERVICE_STARTUP',extract())
    target.write_text(source)
    flags=[verus,'--crate-type','rlib','--num-threads','1','--triggers-mode','silent',
           '--import',f'confined_boundary={exports}/confined_boundary.vir',
           '--extern',f'confined_boundary={exports}/libconfined_boundary.rlib']
    def run(extra):
        return subprocess.run([*flags,*extra,lib],cwd=work,text=True,capture_output=True,timeout=180)
    good=run(['--no-cheating','--compile'])
    count=re.search(r'verification results:: (\d+) verified, 0 errors',good.stdout)
    if good.returncode or not count:
        raise RuntimeError(good.stderr+good.stdout)
    changes={'other_challenge':('server::start(primitives,&nonce,','server::start(primitives,&[0;32],'),
             'send_other_flight':('effects::write_frame(io,&second,48)','effects::write_frame(io,&first,48)'),
             'omit_offer':('if effects::write_frame(io,&offer,max_offer).is_err()', 'if false')}
    for name,(before,after) in changes.items():
        target.write_text(once(source,before,after))
        bad=run(['--verify-only-module','startup','--verify-function','startup'])
        if bad.returncode!=1 or not re.search('error: (precondition not satisfied|postcondition not satisfied|assertion failed)',bad.stderr):
            raise RuntimeError(name+bad.stderr+bad.stdout)
    inputs=[SERVICE,STAGE,issued,receipt,lower,HERE/'check.py',article,fields]
    return {'verified':int(count[1]),'rejected_changes':list(changes),
            'staged_startup_sha256':hashlib.sha256(source.encode()).hexdigest(),
            'inputs_sha256':{str(p.relative_to(ROOT)):digest(p) for p in inputs}}


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(work)),sort_keys=True,indent=2))
