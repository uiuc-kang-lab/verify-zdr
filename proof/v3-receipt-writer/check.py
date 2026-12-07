"""Check arbitrary receipt writer prefixes followed by the V3 private poll."""
import argparse
import json
from pathlib import Path
import re
import sys
import tempfile

HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent/'v3-receipt-completion'))
import importlib.util
spec=importlib.util.spec_from_file_location('receipt_checker',HERE.parent/'v3-receipt-completion/check.py')
receipt=importlib.util.module_from_spec(spec)
spec.loader.exec_module(receipt)
replace=receipt.application.parent.continuity.replace_once


def replay(graph,work):
    base=receipt.HERE/'evidence.json'
    for name,expected in json.loads(base.read_bytes())['inputs_sha256'].items():
        if receipt.digest(receipt.ROOT/name)!=expected:
            raise ValueError(name)
    _,lib,flags=receipt.application.stage(graph,work)
    with lib.open('a') as f:
        f.write(f'\n#[path="{receipt.ROOT}/proof/ideal-attestation/joint_environment.rs"] pub mod joint;\n'
                f'#[path="{receipt.GAME}/experiment.rs"] pub mod experiment;\n')
    with (work/'application_length.rs').open('a') as f:
        f.write(f'\n#[path="{work}/receipt.rs"] pub mod receipt;\n')
    (work/'receipt.rs').write_text((receipt.HERE/'receipt.rs').read_text()+f'\n#[path="{work}/writer.rs"] pub mod writer;\n')
    steps=work/'application_steps.rs.in'
    old='&&& s.account() matches Account::Active(w) && w.order()==o'
    code=replace(steps.read_text(),old,old+' && w.response()==Some(value.response()) && w.receipt_write()==Some(value.flush())')
    for method in ['progress','returned']:
        start=code.index('    pub fn '+method+'(&mut self,socket:usize,output:Output,')
        split=code.index('ensures final(self).preserves_pending(old(self)),',start)
        extra = 'final(self).seats().len()==old(self).seats().len(), ' if method=='returned' else ''
        code=code[:split]+code[split:].replace('ensures ', 'ensures '+extra+'final(self).publication(socket)==old(self).publication(socket), ',1)
    steps.write_text(code)
    article=work/'writer.rs'
    original=(HERE/'writer.rs').read_text()
    article.write_text(original)
    verifier=receipt.application.parent.receiver.game.issued.base
    for scope,method in [(['--verify-only-module','application_length::receipt::writer'],'Sessions::write_then_poll'),
                         (['--verify-root'],'Sessions::progress'),(['--verify-root'],'Sessions::returned')]:
        status,log=verifier.checked([*flags,*scope,'--verify-function',method,lib],work)
        if status or 'verified, 0 errors' not in log: raise ValueError(log[-3500:])
    count=verifier.strict([*flags,'--no-cheating','--compile',lib],work)
    article.write_text(replace(original,'self.progress(a.socket,Output::Receipt','self.progress(a.socket,Output::Request'))
    status,log=verifier.checked([*flags,'--verify-only-module','application_length::receipt::writer',
                                 '--verify-function','Sessions::write_then_poll',lib],work)
    if status!=1 or not re.search(r'error: (postcondition not satisfied|assertion failed)',log): raise ValueError(log[-3500:])
    return {'verified':count,'rejected_change':'transfer_from_request_writer',
            'inputs_sha256':{str(p.relative_to(receipt.ROOT)):receipt.digest(p) for p in [Path(__file__),HERE/'writer.rs',base]}}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('continuity_graph',type=Path)
    args=parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(args.continuity_graph.resolve(),Path(tmp)),sort_keys=True,indent=2))
