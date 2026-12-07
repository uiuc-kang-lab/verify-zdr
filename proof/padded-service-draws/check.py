"""Verify erased generation traces against the exact original service control flow."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

from stage import BOUNDARY,HERE,PROOF,ROOT,once,stage


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(exports,work):
    arm=PROOF/'padded-arm64/evidence.json'
    keys=PROOF/'padded-handshake-keys/evidence.json'
    profile=PROOF/'padded-profile-binding/evidence.json'
    packet=PROOF/'padded-packet-submission/evidence.json'
    for path in (arm,keys,profile):
        d=json.loads(path.read_bytes())
        for f,h in d['inputs_sha256'].items():
            if sha(ROOT/f)!=h: raise ValueError(f)
    src=ROOT/'tee'
    worker=src/'nitro/src/bin/service.rs'
    route=PROOF/'padded-arm64/service.in'
    native=src/'src/noise.rs'
    adapter=src/'src/channel.rs'
    nsm=src/'nitro/src/nsm.rs'
    checks=[(worker,['listener.accept()?','drop(listener);','protocol::serve_model(']),
        (route,['server_primitives(provider,resolver)','effects::read_frame(&mut io,&mut nonce,32)','::server::start(',
                'effects::write_frame(&mut io,&offer','effects::read_frame(&mut io,&mut first,48)','::issued::finish(']),
        (adapter,['primitives:Some(NoisePrimitives::new(resolver)','self.primitives.as_mut()?.keypair()',
                  'Handshake::responder(self.primitives.take()?, private, binding)']),
        (native,['noise_nk::generate_keypair(self)','self.rng.try_fill_bytes(&mut bytes[..]).ok()?;']),
        (nsm,['fill_random_guarded(dest, &mut self.failed','entropy::fill(&mut EntropySource(request), failed, dest)',
              'Nsm::open().ok().map(|n| Box::new(n) as Box<dyn Random>)'])]
    for p,markers in checks:
        text=p.read_text()
        if any(text.count(marker)!=1 for marker in markers) or sorted(text.index(m) for m in markers)!=[text.index(m) for m in markers]:
            raise ValueError(p)
    files=[arm,keys,profile,packet,HERE/'check.py',HERE/'stage.py',HERE/'order.rs',BOUNDARY/'noise_nk.rs',BOUNDARY/'server.rs',
        BOUNDARY/'preimage.rs',BOUNDARY/'handshake.rs',BOUNDARY/'lifecycle.rs',BOUNDARY/'entropy.rs',PROOF/'padded-profile-binding/stage.py',*(p for p,_ in checks)]
    pinned={str(path.relative_to(ROOT)):sha(path) for path in files}
    verus=Path(os.environ['ZDR_VERUS']).resolve()
    receipt=json.loads(packet.read_bytes())
    for root,pins in [(verus.parent,receipt['tools_sha256']),(exports,receipt['confined_boundary_exports'])]:
        if any(sha(root/name)!=pin for name,pin in pins.items()): raise ValueError(root)
    lib=stage(work)
    args=[str(verus),'--crate-type','lib','--num-threads','1','--rlimit','40','--triggers-mode','silent',
        '--extern',f'confined_boundary={exports}/libconfined_boundary.rlib','--import',f'confined_boundary={exports}/confined_boundary.vir']
    def run(flags):
        return subprocess.run([*args,*flags,str(lib)],cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=240)
    good=run(['--no-cheating','--compile'])
    match=re.search(r'verification results:: (\d+) verified, 0 errors',good.stdout)
    if good.returncode or not match:raise ValueError(good.stdout[-6000:])
    changes=[('draw_again_after_validating_config','server','start_logged','let pair=static_draw','let _extra=static_draw(primitives,Tracked(log));\n    let pair=static_draw'),
        ('draw_before_admitting_first_flight','noise','finish_logged','let peer=match read_handshake','let _extra=ephemeral_draw(&mut r.p,Tracked(log));\n    let peer=match read_handshake')]
    for name,module,method,old,new in changes:
        target=work/(module+'.rs');source=target.read_text()
        a,b=source.split('pub fn '+method+'<',1)
        # Retain the uninstrumented endpoint code elsewhere in the module.
        part,rest=b.split('\n}\n',1)
        target.write_text(a+'pub fn '+method+'<'+once(part,old,new)+'\n}\n'+rest)
        failed=run(['--verify-only-module',module,'--verify-function',method])
        target.write_text(source)
        if failed.returncode!=1 or not re.search(r'^error: (postcondition not satisfied|assertion failed)',failed.stdout,re.M):
            raise ValueError(name+failed.stdout[-2400:])
    if any(sha(ROOT/k)!=h for k,h in pinned.items()): raise ValueError('changed source')
    return dict(verified=int(match[1]),inputs_sha256=pinned,rejected_changes=[v[0] for v in changes])


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(),Path(work)),sort_keys=True,indent=2))
