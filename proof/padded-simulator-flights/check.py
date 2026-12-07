"""Check public flight generation and roster projection against the pinned roster exports."""
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
ROOT=PROOF.parent
HELPER=PROOF/'padded-simulator-offer/check.py'
spec=importlib.util.spec_from_file_location('offer_stage',HELPER)
offer=importlib.util.module_from_spec(spec)
spec.loader.exec_module(offer)


def check(exports, cache, work, focus):
    manifest=PROOF/'padded-roster-v2/roster-exports.json'
    pinned=json.loads(manifest.read_bytes())
    if pinned['parent']!=offer.sha(PROOF/'padded-worker-population/evidence.json'):
        raise ValueError('roster receipt')
    artifacts={(exports if 'confined_boundary' in n else cache)/n:v for n,v in pinned['exports'].items()}
    if any(offer.sha(p)!=v for p,v in artifacts.items()):
        raise ValueError('roster imports')
    verus=Path(os.environ['ZDR_VERUS']).resolve()
    tools=json.loads((PROOF/'packet-traffic-privacy/evidence.json').read_bytes())['strict']['tools_sha256']
    if any(offer.sha(verus.parent/k)!=v for k,v in tools.items()):
        raise ValueError('toolchain')
    joint=PROOF/'padded-joint-schedule'
    deps,inputs,artifacts=offer.load(joint/'check.py').stage(exports,cache,work)
    src=work/'src'
    lib=src/'lib.rs'
    kernel=PROOF/'ideal-attestation'
    env=str(kernel/'joint_environment.rs')
    if lib.read_text().count(env)!=1:raise ValueError('joint game')
    lib.write_text(lib.read_text().replace(env,str(kernel/'joint_game.rs')))
    paths=inputs+offer.stage_provider(src)+[HELPER,manifest,HERE/'check.py',kernel/'joint_game.rs',kernel/'joint_routing.rs']
    for source in [joint/'application.rs',joint/'ideal.rs',joint/'network_ideal.rs',PROOF/'shared-responder-v2/forward.rs']:
        shutil.copyfile(source,src/source.name)
        paths.append(source)
    for name in ['client','nitro_client']:
        path=ROOT/'tee/boundary/src'/f'{name}.rs'
        shutil.copyfile(path,src/path.name)
        paths.append(path)
    for name,projection in [('client',PROOF/'issued-responder-flight/accepted.rs'),('server',HERE/'valid.rs')]:
        with (src/f'{name}.rs').open('a') as sink:
            sink.write(projection.read_text())
        paths.append(projection)
    for name in ['flights','operands','network']:
        path=HERE/f'{name}.rs'
        shutil.copyfile(path,src/path.name)
        paths.append(path)
    lib=src/'lib.rs'
    lib.write_text(lib.read_text()+'pub mod application;pub mod ideal;pub mod network_ideal;pub mod forward;pub mod network;extern crate alloc; pub use confined_boundary::{attestation_acceptance,offer,policy,same_digest,handshake,composition,records};pub mod provider;pub mod preimage;pub mod server;pub mod client;pub mod nitro_client;pub mod flights;pub mod operands;')
    flags=[verus,'--crate-type','lib','--num-threads','1','--rlimit','40','--triggers-mode','silent',*deps]
    def run(opts):
        return subprocess.run([*flags,*opts,lib],cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=320)
    good=run(['--verify-only-module','flights','--verify-only-module','operands','--verify-only-module','network'] if focus else ['--no-cheating','--compile'])
    passed=re.search(r'^verification results:: (\d+) verified, 0 errors',good.stdout,re.M)
    if good.returncode or not passed:
        raise ValueError(good.stdout[-6200:])
    if focus:return int(passed[1])
    changes=[('generate_second_after_short_first','flights','respond','if f.flight.prefix.len()!=52','if f.flight.prefix.len()>52'),
             ('start_reply_at_zero','flights','fragment','self.prefix.as_slice()[offset..]','self.prefix.as_slice()[0..]'),
             ('misroute_first_flight','network','matched','Some((q.address,cur.phase,cur.offset,q.budget))','Some((0,cur.phase,cur.offset,q.budget))'),
             ('swap_second_packet','operands','packets','stopped::second_read(p,h,b)','stopped::second_read(p,h,a)')]
    for label,mod,fn,old,new in changes:
        path=src/(mod+'.rs');original=path.read_text()
        if original.count(old)!=1:raise ValueError(label)
        path.write_text(original.replace(old,new))
        bad=run(['--verify-only-module',mod,'--verify-function',fn])
        if bad.returncode!=1 or not re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)',bad.stdout,re.M):
            raise ValueError(label+'\n'+bad.stdout[-4200:])
        path.write_text(original)
    return {'verified':int(passed[1]),'rejected_changes':[c[0] for c in changes],
            'inputs_sha256':{str(p.relative_to(ROOT)):offer.sha(p) for p in paths}}


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(sys.argv[1]),Path(sys.argv[2]),Path(tmp),'--focus' in sys.argv),sort_keys=True,indent=2))
