"""Verify mixed-profile rejection from the two original approval and issuer implementations."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from stage import LEGACY,PADDED,once,stage_preimage

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
SOURCE=ROOT/'tee/boundary/src'
NAMES=('preimage','offer','policy','client','server','records','composition','handshake')


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(work,padded):
    work.mkdir()
    for name in NAMES:
        shutil.copyfile(SOURCE/(name+'.rs'),work/(name+'.rs'))
    original=(SOURCE/'preimage.rs').read_text()
    alternate=stage_preimage(original)
    (work/'preimage.rs').write_text(alternate if padded else original)
    (work/'other_preimage.rs').write_text(original if padded else alternate)
    server=(SOURCE/'server.rs').read_text()
    projection = """pub proof fn offered_profile<P:Primitives>(started:Started<P::Handshake>,nonce:&[u8;32],
        deployment:&[[u8;32];4],q:u32,r:u32,bytes:Seq<u8>)
        requires bound::<P>(started,nonce,deployment,q,r),started.encoded(bytes),
        ensures deployment@[3]==P::digest(preimage::configuration_input(q,r)),
            deployment@[3]@==bytes.subrange(132,164),q==offer::word(bytes,164),r==offer::word(bytes,168),
    {}
    """
    server=once(server,'pub fn start<P:',projection+'pub fn start<P:')
    (work/'other_server.rs').write_text(once(server,'offer,preimage,same_digest','offer,other_preimage as preimage,same_digest'))
    shutil.copyfile(HERE/'profile.rs',work/'profile.rs')
    lib=work/'lib.rs'
    base=(SOURCE/'lib.rs').read_text()
    lib.write_text(base[:base.index('pub mod records;')]+''.join(f'pub mod {n};\n' for n in (*NAMES,'other_server','other_preimage','profile'))+base[base.index('verus! {'):base.index('/// Changing bytes outside')]+ '\n}\n')
    verus=Path(os.environ['ZDR_VERUS'])
    pins=json.loads((ROOT/'proof/response-header-choice/evidence.json').read_bytes())['tools_sha256']
    if any(digest(verus.parent/n)!=v for n,v in pins.items()): raise ValueError('different pinned verifier')
    flags=[verus,'--crate-type','lib','--num-threads','1','--triggers-mode','silent','--out-dir',work]
    def run(extra):
        return subprocess.run([*flags,*extra,lib],cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    good=run(['--no-cheating','--compile'])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count: raise ValueError(good.stdout[-5000:])
    article=work/'profile.rs'
    article.write_text(once(article.read_text(),'C::digest(preimage::configuration_input(q,r))!=S::digest(other_preimage::configuration_input(q,r)),','true,'))
    bad=run(['--verify-only-module','profile','--verify-function','check_foreign'])
    if bad.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied)',bad.stdout,re.M):
        raise ValueError('missing digest-separation control: '+bad.stdout[-3000:])
    return int(count[1])


def main():
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        counts={n:check(work/n,p) for n,p in [('legacy_client',False),('padded_client',True)]}
    caps=(16392).to_bytes(4,'big')+(61440).to_bytes(4,'big')
    hashes={n:hashlib.sha256(prefix.replace(r'\0','\0').encode()+b'Noise_NK_25519_ChaChaPoly_SHA256'+caps).hexdigest()
            for n,prefix in [('legacy',LEGACY),('padded',PADDED)]}
    if len(set(hashes.values()))!=2:raise ValueError('profile digest collision at documented caps')
    files=[SOURCE/(n+'.rs') for n in ('lib',*NAMES)]+[HERE/n for n in ['profile.rs','stage.py','check.py']]
    print(json.dumps({'strict_verified':counts,'documented_caps':[16392,61440],'configuration_sha256':hashes,
                      'rejected_change_in_both_arms':'drop_reached_digest_separation',
                      'inputs_sha256':{str(f.relative_to(ROOT)):digest(f) for f in files}},sort_keys=True,indent=2))


if __name__=='__main__': main()
