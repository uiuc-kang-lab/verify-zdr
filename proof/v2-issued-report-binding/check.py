"""Prove attested application integrity from the reached issuer's returned user data."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'attested-duplex-keys'))
import numerical as parent


def verify(duplex,registered,work):
    lib=parent.stage(duplex,registered,work)
    p=lib.with_name('duplex_response.rs')
    expected=json.loads((parent.HERE/'numerical-evidence.json').read_bytes())
    if parent.sha(p)!=expected['changed_theorem_sha256']:
        raise ValueError('changed attested numerical theorem')
    source=p.read_text()
    start=source.index('        N::digest(preimage::deployment_input(&e.deployment))==P::digest')
    end=source.index('        crate::noise_nk::dh_agreement',start)
    source=source[:start]+'        crate::issuer_binding::returns_binding(e.offer.skip(176),e.transport.session().binding),\n'+source[end:]
    line='    assert(handshake::matching(h.send,e.transport));'
    p.write_text(parent.once(source,line,'    crate::issuer_binding::approved_field::<A,N>(h.origin,policy,nonce,e.transport.session().binding);\n'+line))
    helper=(HERE/'binding.rs').read_text()
    extraction=HERE.parent/'approval-statement-reuse/extraction.rs'
    prior=extraction.read_text()
    unique=prior[prior.index('proof fn envelope('):prior.index('proof fn verification<')]
    helper=parent.once(helper,'// ORIGINAL ENVELOPE UNIQUENESS',unique)
    module=lib.with_name('issuer_binding.rs')
    module.write_text(helper)
    with lib.open('a') as f:
        f.write('\n#[cfg(verus_keep_ghost)] pub mod issuer_binding;\n')
    verus=Path(os.environ['ZDR_VERUS'])
    tools=json.loads(parent.PARENT.read_bytes())['tools_sha256']
    if any(parent.sha(verus.parent/n)!=v for n,v in tools.items()):
        raise ValueError('different verifier')
    flags=[verus,'--crate-type','lib','--num-threads','1','--rlimit','60','--triggers-mode','silent']
    def run(extra):
        return subprocess.run([*flags,*extra,lib],cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    good=run(['--no-cheating'])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count:
        raise ValueError(good.stdout[-5000:])
    module.write_text(parent.once(helper,'&& c.report_data==user_data','&& true'))
    bad=run(['--verify-only-module','issuer_binding','--verify-function','approved_field'])
    if bad.returncode!=1 or not re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)',bad.stdout,re.M):
        raise ValueError(bad.stdout[-4000:])
    return {'strict_verified':int(count[1]),'rejected_changes':['discard_issued_user_data'],
            'source_sha256':{p.name:parent.sha(p) for p in [Path(__file__),HERE/'binding.rs',extraction,parent.HERE/'numerical-evidence.json']},
            'transformed_theorem_sha256':parent.sha(p),'pinned_tools_sha256':tools}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('registered_src',type=Path)
    parser.add_argument('--duplex-src',type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as scratch:
        root=Path(scratch)
        print(json.dumps(verify(args.duplex_src or parent.prior(root),args.registered_src,root/'proof'),sort_keys=True,indent=2))
