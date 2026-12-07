"""Verify the experimental padding codec and check rejection of altered encoders and decoders."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE=Path(__file__).resolve().parent
PINS=HERE.parent/'response-header-choice/evidence.json'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def verify(work):
    tools=json.loads(PINS.read_bytes())['tools_sha256']
    verus=Path(os.environ['ZDR_VERUS']).resolve()
    if any(sha(verus.parent/name)!=value for name,value in tools.items()):
        raise ValueError('different pinned verifier')
    path=work/'codec.rs'
    source=(HERE/'codec.rs').read_text()
    path.write_text(source)
    flags=[verus,'--crate-type','lib','--num-threads','1','--triggers-mode','silent','--out-dir',work]
    def run(extra):
        return subprocess.run([*flags,*extra,path],text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    good=run(['--no-cheating','--compile'])
    count=re.search(r'^verification results:: (\d+) verified, 0 errors$',good.stdout,re.M)
    if good.returncode or not count: raise ValueError(good.stdout)
    controls=[
        ('size_for_actual_record','encode','let end=4+header+limit as usize;', 'let end=4+n;'),
        ('accept_nonzero_fill','decode','if padded[i]!=0 {','if false {'),
        ('truncate_original_body','decode','out.extend_from_slice(record);','out.extend_from_slice(&record[..0]);'),
    ]
    for label,function,old,new in controls:
        if source.count(old)!=1: raise ValueError(old)
        path.write_text(source.replace(old,new))
        bad=run(['--verify-root','--verify-function',function])
        if (bad.returncode!=1 or not re.search(r'^error: (assertion failed|invariant not satisfied|postcondition not satisfied)',bad.stdout,re.M)
                or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',bad.stdout)):
            raise ValueError(label+'\n'+bad.stdout)
    return {'verified':int(count[1]),'codec_sha256':sha(HERE/'codec.rs'),'checker_sha256':sha(Path(__file__)),
            'tool_receipt_sha256':sha(PINS),'rejected_changes':[case[0] for case in controls]}


if __name__=='__main__':
    with tempfile.TemporaryDirectory() as temp:
        print(json.dumps(verify(Path(temp)),indent=2,sort_keys=True))
