"""Qualify the receipt poll inside the actual V3 application and original experiment."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
APP=HERE.parent/'v3-application-length'
GAME=HERE.parent/'v3-length-experiment'
sys.path.insert(0,str(APP))
import check_application_length as application


def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def check(graph,work):
    for directory in [APP,GAME]:
        receipt=json.loads((directory/'evidence.json').read_bytes())
        pins=receipt.get('inputs_sha256', receipt.get('source_sha256',{}))
        for name,expected in pins.items():
            path=(ROOT if directory==GAME else APP)/name
            if digest(path)!=expected: raise ValueError(name)
    _,lib,flags=application.stage(graph,work)
    joint=ROOT/'proof/ideal-attestation/joint_environment.rs'
    with lib.open('a') as f:
        f.write(f'\n#[path="{joint}"] pub mod joint;\n#[path="{GAME}/experiment.rs"] pub mod experiment;\n')
    with (work/'application_length.rs').open('a') as f:
        f.write(f'\n#[path="{work}/receipt.rs"] pub mod receipt;\n')
    steps=work/'application_steps.rs.in'
    old='&&& s.account() matches Account::Active(w) && w.order()==o'
    new=old+' && w.response()==Some(value.response()) && w.receipt_write()==Some(value.flush())'
    steps.write_text(application.parent.continuity.replace_once(steps.read_text(),old,new))
    article=work/'receipt.rs'
    original=(HERE/'receipt.rs').read_text()
    article.write_text(original)
    verifier=application.parent.receiver.game.issued.base
    for module,method in [('', 'Sessions::complete'),('application_length::receipt','Sessions::receipt_poll')]:
        scope=['--verify-only-module',module] if module else ['--verify-root']
        status,log=verifier.checked([*flags,*scope,'--verify-function',method,lib],work)
        if status or 'verified, 0 errors' not in log: raise ValueError(log[-3500:])
    count=verifier.strict([*flags,'--no-cheating','--compile',lib],work)
    for old,new in [('(a.attempt,a.context)','(a.context,a.attempt)'),('awaiting_receipt:f.awaiting_receipt.remove(k)','awaiting_receipt:f.awaiting_receipt')]:
        article.write_text(application.parent.continuity.replace_once(original,old,new))
        status,log=verifier.checked([*flags,'--verify-only-module','application_length::receipt','--verify-function','Sessions::receipt_poll',lib],work)
        if status!=1 or not re.search(r'error: (postcondition not satisfied|assertion failed)',log): raise ValueError(log[-3500:])
    return {'verified':count,'rejected_changes':['swap_recipient_coordinates','retain_delivered_record'],
            'inputs_sha256':{str(p.relative_to(ROOT)):digest(p) for p in [Path(__file__),HERE/'receipt.rs',APP/'evidence.json',GAME/'evidence.json']}}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('continuity_graph',type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(args.continuity_graph.resolve(),Path(tmp)),sort_keys=True,indent=2))
