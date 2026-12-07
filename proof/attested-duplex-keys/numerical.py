"""Check the attested output theorem from the four reached ChaCha20-Poly1305 interpretations."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from check_keys import HERE, PARENT, prior, sha, once, prepare

TRAFFIC=HERE.parent/'duplex-traffic-keys'
LAWS="""        forall|k:Seq<u8>,m:Seq<u8>| k.len()==32 && m.len()<=65519 ==>
            #[trigger] K::open_model(k,0,Seq::empty(),K::seal_model(k,0,Seq::empty(),m))==Some(m),"""
LOCAL="""        crate::traffic::sending(h.send), crate::traffic::receiving(e.transport,e.request_cipher),
        crate::traffic::sending(e.transport), crate::traffic::receiving(h.send,e.response_cipher),"""


def stage(duplex,registered,work):
    lib=prepare(duplex,registered,work)
    source=lib.with_name('duplex_response.rs')
    code=once(source.read_text(),LAWS,LOCAL)
    code=once(code,'    c.packet_operations(e.request_cipher,h.request);','''    crate::traffic::same_key(c,s,e.request_cipher);
    crate::traffic::same_key(s,c,e.response_cipher);
    c.packet_operations(e.request_cipher,h.request);''')
    source.write_text(code)
    shutil.copyfile(TRAFFIC/'traffic.rs',lib.with_name('traffic.rs'))
    with lib.open('a') as output:
        output.write('\n#[cfg(verus_keep_ghost)] pub mod traffic;\n')
    return lib


def verify(duplex,registered,work):
    p=json.loads((TRAFFIC/'evidence.json').read_bytes())
    if sha(TRAFFIC/'traffic.rs')!=p['staged_modules_sha256']['traffic.rs']:
        raise ValueError('different first-packet numerical proof')
    verus=Path(os.environ['ZDR_VERUS'])
    tools=json.loads(PARENT.read_bytes())['tools_sha256']
    if any(sha(verus.parent/n)!=v for n,v in tools.items()):
        raise ValueError('different compiler or solver')
    lib=stage(duplex,registered,work)
    flags=[verus,'--crate-type','lib','--num-threads','1','--rlimit','60','--triggers-mode','silent']
    def run(args):
        return subprocess.run([*flags,*args,lib],cwd=work,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    good=run(['--no-cheating'])
    count=re.search(r'^verification results:: ([1-9]\d*) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count:
        raise ValueError(good.stdout)
    path=lib.with_name('duplex_response.rs')
    original=path.read_text()
    for operand in ('h.send,e.response_cipher','e.transport,e.request_cipher'):
        old='crate::traffic::receiving('+operand+')'
        try:
            path.write_text(once(original,old,'true'))
            bad=run(['--verify-only-module','duplex_response','--verify-function','*completed'])
        finally:
            path.write_text(original)
        if (not bad.returncode or 'error: precondition not satisfied' not in bad.stdout or
                'duplex_response.rs:' not in bad.stdout or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',bad.stdout)
                or re.search(r'error\[E|timed out|resource limit|internal error',bad.stdout,re.I)):
            raise ValueError('missing reached interpretation '+operand+'\n'+bad.stdout)
    return {'strict_verified':int(count[1]),'changed_theorem_sha256':sha(path),
            'source_sha256':sha(Path(__file__)),'numerical_parent_sha256':sha(TRAFFIC/'evidence.json'),
            'attested_duplex_receipt_sha256':sha(HERE/'evidence.json'),
            'rejected_changes':['drop_client_ciphertext_interpretation','drop_service_ciphertext_interpretation']}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('registered_src',type=Path)
    parser.add_argument('--duplex-src',type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        base=Path(tmp)
        print(json.dumps(verify(args.duplex_src or prior(base),args.registered_src,base/'numerical'),sort_keys=True,indent=2))
