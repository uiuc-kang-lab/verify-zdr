"""Qualify the revised attestation parser, sealed application streams and ciphertext receipt together."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile

from stage_keys import HERE, once, prepare, sha

ROOT=HERE.parents[1]
BASE='67f27cf4e9d8f258865953fe5e0b4d90190a5d19'
PARENT=HERE.parent/'duplex-application-response/evidence.json'


def prior(work):
    # The original qualifier authenticates its contemporaneous parser sources.
    # Recreate that baseline before substituting the two revised parser modules.
    checkout=work/'parent'
    checkout.mkdir()
    files=['tee/boundary','tee/nitro','tee/src','proof']
    archive=work/'parent.tar'
    with archive.open('wb') as output:
        subprocess.run(['git','archive',BASE,*files],cwd=ROOT,check=True,stdout=output)
    with tarfile.open(archive) as inputs:
        inputs.extractall(checkout,filter='data')
    archive.unlink()
    dst=work/'duplex'
    dst.mkdir()
    cmd="import runpy,sys; from pathlib import Path; runpy.run_path('proof/duplex-application-response/stage.py')['stage'](Path(sys.argv[1]))"
    subprocess.run([sys.executable,'-B','-c',cmd,str(dst)],cwd=checkout,check=True)
    return dst/'boundary'


def source_selection():
    session=HERE.parent/'attested-client-session/check.py'
    subprocess.run([sys.executable,'-B','-c',
        "import runpy,sys; runpy.run_path(sys.argv[1])['sources']()",str(session)],cwd=ROOT,check=True)
    channel=ROOT/'tee/src/channel.rs'
    protocol=ROOT/'tee/nitro/src/protocol.rs'
    checks={
        channel: ('pub type NoiseHandshake = noise_nk::Handshake<NoisePrimitives>;',
                  'impl confined_boundary::nitro_client::Initiator for NoiseInitiator { type Handshake = NoiseHandshake;',
                  'Some(noise_nk::Handshake::initiator(primitives,key,binding))',
                  "impl<P: EvidenceProvider> checked_server::Primitives for ServerPrimitives<'_, P> { type Private = NoiseSecret; type Handshake = NoiseHandshake;",
                  'Some(noise_nk::Handshake::responder(self.primitives.take()?, private, binding))'),
        protocol: ('impl effects::Hash for ReceiptHash { fn sha256(bytes:&[u8])->[u8;32] { Sha256::digest(bytes).into() }',)
    }
    for path,parts in checks.items():
        text=''.join(path.read_text().split())
        if any(text.count(''.join(part.split()))!=1 for part in parts):
            raise ValueError('different selected source route '+str(path))
    return {str(p.relative_to(ROOT)):sha(p) for p in (*checks,session,ROOT/'tee/nitro/src/verify.rs',ROOT/'tee/nitro/src/bin/client.rs')}


def verify(registered,work,duplex):
    selected=source_selection()
    lib=prepare(duplex,registered,work/'qualified')
    verus=Path(os.environ['ZDR_VERUS'])
    tools=json.loads(PARENT.read_bytes())['tools_sha256']
    if any(sha(verus.parent/n)!=v for n,v in tools.items()):
        raise ValueError('different pinned verifier')
    flags=[verus,'--crate-type','lib','--num-threads','1','--rlimit','60','--triggers-mode','silent']
    def run(extra):
        return subprocess.run([*flags,*extra,lib],cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    good=run(['--no-cheating'])
    count=re.search(r'^verification results:: ([1-9]\d*) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count:
        raise ValueError(good.stdout)
    controls={}
    for name,module,fn,old,new in (
            ('omit original client split','attested_client_session','delivered','&&& N::Handshake::unused_transport(start)\n','&&& true\n'),
            ('omit original responder split','duplex_response','observed','&&& <P::Handshake as handshake::Crypto>::unused_transport(t)','&&& true'),
            ('omit request-to-reply key continuity','attested_client_session','delivered','&&& (start.independent_receiver() ==> start.incoming(h.encrypted_response)==Some(h.response))','&&& true'),
            ('accept a receipt for a different ciphertext','effects','serve','if received!=32 || !crate::same_digest(&receipt,&digest)','if received!=32')):
        path=lib.with_name(module+'.rs')
        source=path.read_text()
        try:
            path.write_text(once(source,old,new))
            m,f=('effects','serve') if fn=='serve' else ('duplex_response','completed')
            bad=run(['--verify-only-module',m,'--verify-function','*'+f])
        finally:
            path.write_text(source)
        errors=re.findall(r'^error: (precondition not satisfied|postcondition not satisfied|assertion failed)$',bad.stdout,re.M)
        if (not bad.returncode or not errors or m+'.rs:' not in bad.stdout or
                not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',bad.stdout)
                or re.search(r'error\[E|timed out|resource limit|internal error',bad.stdout,re.I)):
            raise ValueError(name+'\n'+bad.stdout)
        controls[name]=sorted(set(errors))
    return {'duplex_parent_commit':BASE,'duplex_parent_sha256':sha(PARENT),
            'issuer_transport_parent_sha256':sha(HERE.parent/'approved-issuer-transport/evidence.json'),
            'selected_sources_sha256':selected,'strict_verified':int(count[1]),'semantic_controls':controls,'tools_sha256':tools,
            'staged_sources_sha256':{p.name:sha(p) for p in sorted(lib.parent.glob('*.rs'))},
            'inputs_sha256':{n:sha(HERE/n) for n in ('check_keys.py','stage_keys.py','agree.rs.in')}}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('registered_src',type=Path)
    parser.add_argument('--duplex-src',type=Path,help='Use an already staged duplex input with the recorded module hashes')
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        print(json.dumps(verify(args.registered_src,work,args.duplex_src or prior(work)),sort_keys=True,indent=2))
