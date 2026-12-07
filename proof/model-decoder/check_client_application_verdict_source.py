"""Strict replay of the exact production parser composed with the protected receipt lane."""
import argparse
import json
from pathlib import Path
import re
import shutil
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(ROOT/'proof/noise-packets'))
from check_application_lane import stage
from check_executable_observer import capture, sha, strict


def source(work,verus,negative=True):
    crate = stage(work)
    records = ROOT/'tee/boundary/src/records.rs'
    adapter = HERE/'client_application_verdict.rs'
    shutil.copyfile(records,crate.with_name('records.rs'))
    target = crate.with_name(adapter.name)
    shutil.copyfile(adapter,target)
    crate.write_text(crate.read_text()+'pub mod records;\npub mod client_application_verdict;\n')
    options = [verus,'--crate-type','lib','--num-threads','1','--triggers-mode','silent','--no-cheating']
    checked = strict([*options,crate],work)
    rejected = []
    text = adapter.read_text()
    if negative:
        for label,old,new in (
                ('always authorize','lane.receipt_decision(status.is_some());','lane.receipt_decision(true);'),
                ('accept another response ID','records::validate_response(plaintext, id, maximum)','records::validate_response(plaintext, &[0;8], maximum)'),
                ('discard valid nonzero statuses','lane.receipt_decision(status.is_some());','lane.receipt_decision(status == Some(0));'),
                ('ignore returned open length','count == Some(plaintext.len()) {','count.is_some() {')):
            if text.count(old)!=1:
                raise ValueError('changed source control '+label)
            target.write_text(text.replace(old,new))
            code,log = capture([*options,crate],work,ok=False)
            if code==0 or not re.search(r'error: postcondition not satisfied\n\s*--> [^\n]*client_application_verdict.rs:',log):
                raise ValueError('wrong protected decision control: '+label+'\n'+log)
            rejected.append(label)
    return {'verified_including_dependencies':checked,'rejected_controls':rejected,
            'staged_sources':{str(p.relative_to(work)):sha(p) for p in sorted(work.rglob('*.rs')) if p!=target},
            'parser_sha256':sha(records),'adapter_sha256':sha(adapter),'source_checker_sha256':sha(Path(__file__)),
            'tools_sha256':{n:sha(verus.parent/n) for n in ('verus','rust_verify','vstd.vir','z3')}}


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('verus',type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(source(Path(tmp),args.verus.resolve()),indent=2,sort_keys=True))
