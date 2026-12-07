"""Compile the original generic and finite-stream endpoint bodies together and verify stopped pairs."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PROOF=HERE.parent
APP=PROOF/'padded-approved-session'
spec=importlib.util.spec_from_file_location('endpoint_stage',APP/'stage.py')
shared=importlib.util.module_from_spec(spec)
spec.loader.exec_module(shared)

def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def once(s,a,b):
    if s.count(a)!=1: raise ValueError('source changed: '+a)
    return s.replace(a,b)

def append(path,addition):
    with path.open('a') as stream:
        stream.write('\n'+addition+'\n')

def endpoint_copy(source, replacements):
    # Keep the qualified enum and imports once in their original module.
    body='verus! {\nimpl<P:'+source.split('impl<P:',1)[1]
    for old,new in replacements:
        body=once(body,old,new)
    return body

def qualify(exports,work):
    reader=PROOF/'padded-fixed-read/reader.rs'
    client=PROOF/'padded-client-read/client_read.rs'
    server=PROOF/'padded-server-read/service.rs'
    issued=PROOF/'padded-issued-session/issued.rs'
    handler=PROOF/'padded-handler/handler.rs'
    confirmed=PROOF/'padded-confirmed-response/confirmed.rs'
    parents=[p.parent/'evidence.json' for p in [reader,client,server]]
    for p in parents:
        for file,wanted in json.loads(p.read_bytes())['inputs_sha256'].items():
            if sha(ROOT/file)!=wanted: raise ValueError(file)
    lower=PROOF/'padded-packet-submission/evidence.json'
    pins=json.loads(lower.read_bytes())
    for name,wanted in pins['confined_boundary_exports'].items():
        if sha(exports/name)!=wanted: raise ValueError(name)
    verifier=Path(os.environ['ZDR_VERUS'])
    for name,wanted in pins['tools_sha256'].items():
        if sha(verifier.parent/name)!=wanted: raise ValueError(name)
    rustc=Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())
    if sha(rustc)!=pins['rustc_sha256']: raise ValueError('rustc')
    lib=shared.stage(work,client_extension=APP/'approved.rs',extra_modules=[issued,confirmed,HERE/'finite.rs',HERE/'pair.rs'])
    fixed=lib.with_name('fixed_read.rs')
    shutil.copyfile(reader,fixed)
    append(lib,'pub mod fixed_read;')
    # Under concrete method resolution read_exact is Finite's verified inherent
    # body. Its public effects::Io implementation forwards to the same body.
    original=reader.read_text()
    f='verus! {\npub fn read<'+original.split('pub fn read<',1)[1]
    f=once(f,'read<I:Io>(io:&mut I,','finite_read(io:&mut crate::finite::Finite,')
    f=once(f,'    ensures ','''    ensures !complete ==> final(io).log()==old(io).log().push(confined_boundary::effects::Call::Read(old(wire).len() as nat,old(io).remaining(),false)) &&
            final(io).received()==old(io).received()+old(io).remaining() &&
            final(io).remaining().len()==0 && final(wire)@.take(old(io).remaining().len() as int)==old(io).remaining(),
        final(io).log()==old(io).log().push(confined_boundary::effects::Call::Read(old(wire).len() as nat,final(io).received().skip(old(io).received().len() as int),complete)),
        complete==(old(wire).len()<=old(io).remaining().len()),
        ''')
    f=once(f,"    complete\n}", """    proof {
        if !complete {assert(io.received().skip(old(io).received().len() as int) =~= old(io).remaining());}
    }
    complete
}""")
    append(fixed,f)
    client_module=lib.with_name('client.rs')
    append(client_module,client.read_text())
    append(client_module,endpoint_copy(client.read_text(),[
        ('read_and_deliver<I:PaddedIo,D:PaddedHash>(self,io:&mut I','finite_read_and_deliver<D:PaddedHash>(self,io:&mut crate::finite::Finite'),
        ('self.valid(),', 'self.valid(),old(io).remaining().len()<old(wire).len(),old(wire).len()==self.approval().max_response+34,'),
        ('        ensures ','''        ensures result is Stopped && final(io).log()==old(io).log().push(confined_boundary::effects::Call::Read(old(wire).len() as nat,old(io).remaining(),false)) && final(io).received()==old(io).received()+old(io).remaining() && final(io).remaining().len()==0,
            '''),
        ('crate::fixed_read::read(io,wire)','crate::fixed_read::finite_read(io,wire)'),
        ('self.deliver::<I,D>','self.deliver::<crate::finite::Finite,D>'),
    ]))
    server_module=lib.with_name('issued.rs')
    append(server_module,handler.read_text())
    append(server_module,server.read_text())
    append(server_module,endpoint_copy(server.read_text(),[
        ('serve<H:handler_composition::Handler,I:ServiceIo,D:ReceiptHash>(self,io:&mut I','finite_serve<H:handler_composition::Handler,D:ReceiptHash>(self,io:&mut crate::finite::Finite'),
        ('old(handler).ready(),','old(handler).ready(),self.request_limit()<=61440,old(input).len()==self.request_limit()+33,old(io).remaining().len()<old(input).len(),'),
        ('        ensures ','''        ensures end is ShortRead && final(io).log()==old(io).log().push(confined_boundary::effects::Call::Read(old(input).len() as nat,old(io).remaining(),false)) && final(io).received()==old(io).received()+old(io).remaining() && final(io).remaining().len()==0,
            '''),
        ('fixed_read::read(io,input)','fixed_read::finite_read(io,input)'),
        ('confirmed::respond::<P,I,D>','confirmed::respond::<P,crate::finite::Finite,D>'),
    ]))
    sources=[Path(__file__).resolve(),HERE/'finite.rs',HERE/'pair.rs',APP/'stage.py',reader,client,server,handler,issued,confirmed,lower,*parents]
    source_pins={str(p.relative_to(ROOT)):sha(p) for p in sources}
    def check(opts):
        command=[verifier,'--crate-name','stopped_pair','--crate-type','rlib','--num-threads','1','--triggers-mode','silent',
            '--import',f'confined_boundary={exports}/confined_boundary.vir','--extern',f'confined_boundary={exports}/libconfined_boundary.rlib',
            '--out-dir',work,*opts,lib]
        return subprocess.run(command,cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=240)
    good=check(['--no-cheating','--compile'])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count: raise RuntimeError(good.stdout[-6000:])
    controls=[('ignore_byte_differences','pair','clients','(public(a)==public(b))==(x==y)','public(a)==public(b)'),
              ('hide_consumed_request_byte','pair','servers','public(b)==(y,Seq::empty())','public(b)==(y.skip(1),Seq::empty())'),
              ('ignore_differing_ciphertext_weight','pair','stopped_cost','if x!=y{w}else{0nat}','if x!=y{0nat}else{0nat}'),
              ('skip_copied_input','finite','Finite::read_exact','dest[..n].copy_from_slice(&self.data[start..end]);','')]
    for label,module,fn,a,b in controls:
        path=lib.with_name(module+'.rs')
        original=path.read_text()
        path.write_text(once(original,a,b))
        bad=check(['--verify-only-module',module,'--verify-function',fn])
        if bad.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied)',bad.stdout,re.M):
            raise RuntimeError(label+'\n'+bad.stdout[-4000:])
        path.write_text(original)
    if any(sha(ROOT/file)!=wanted for file,wanted in source_pins.items()): raise ValueError('changed source')
    return {'strict_verified':int(count[1]),'rejected_changes':[c[0] for c in controls],'inputs_sha256':source_pins}
if __name__=='__main__':
    parser=argparse.ArgumentParser()
    parser.add_argument('exports',type=Path)
    with tempfile.TemporaryDirectory() as scratch:
        print(json.dumps(qualify(parser.parse_args().exports.resolve(),Path(scratch)),sort_keys=True,indent=2))
