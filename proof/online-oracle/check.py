#!/usr/bin/env python3
"""Verify the online query adapter, exact finite marginal and cryptographic query."""
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
import os
from pathlib import Path
import subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
OUT = Path(os.environ.get('ZDR_PROOF_OUTPUT', ROOT / 'target/online-oracle'))
BINDING=HERE.parent/'binding-monitor'
spec=importlib.util.spec_from_file_location('binding',BINDING/'check.py')
binding=importlib.util.module_from_spec(spec)
spec.loader.exec_module(binding)
binding.HERE=HERE
binding.OUT=binding.signed.OUT=binding.signed.gate.OUT=OUT
signed=binding.signed
signed.SOURCE_CONTROLS={
    'omit-unused-signing-coin-mass': ('finite_oracle',
        'Choice::Leaf(f)=>weight(rs)*expectation(ls,|l:L| p(f(l)))',
        'Choice::Leaf(f)=>expectation(ls,|l:L| p(f(l)))','finite_oracle','one_step'),
    'register-another-key': ('online_oracle','let key=(f.pk)(seed);State','let key=(f.pk)(Seq::empty());State',
        'online_oracle','open_channel'),
    'return-private-signing-seed': ('online_oracle','view:s.view.push(Answer::Signed(sig)),pairs:s.pairs',
        'view:s.view.push(Answer::Signed(old.secret)),pairs:s.pairs','online_oracle','signing_channel'),
    'verify-a-different-input': ('online_extract','Op::Check(i,r.input,r.signature)','Op::Check(i,Seq::empty(),r.signature)',
        'online_extract','submitted'),
    'forget-public-check-use': ('online_policy','t.checks[i as int].1+1','t.checks[i as int].1','online_policy','public_step'),
    'ignore-shared-signing-archive': ('online_loss',
        '|| observed.audit.unwrap().archive!=oracle::archive(s) || extract::request(f,b,s,q) is None',
        '|| extract::request(f,b,s,q) is None','online_loss','transition'),
    'flag-a-clean-receipt': ('online_loss','None=>(x.source_hit,x.unmatched),Some(q)=>',
        'None=>(true,x.unmatched),Some(q)=>','online_loss','transition'),
    'discard-unmatched-game-mass': ('online_loss','if x.unmatched {1nat}else{0nat}',
        'if x.unmatched {0nat}else{0nat}','online_loss','game_bound'),
}


def rejected(name):
    # one_step discharges an auxiliary arithmetic goal before the false postcondition.
    return signed.rejected(name, verified_subgoals=int(name == 'omit-unused-signing-coin-mass'))


def expected_model():
    source=(BINDING/'monitor.cv').read_text()
    source=signed.replace(source,'get signatures(=pk,=inp) in out(verify,true) else event loss();out(verify,false))))',
        '(get signatures(=pk,=inp) in out(verify,true) else event loss();out(verify,false))\n'
        '          else out(verify,false))))')
    return signed.replace(source,'if x<>y && H256(h256,x)=H256(h256,y) then event loss();out(compare,true)))',
        'if x<>y && H256(h256,x)=H256(h256,y) then (event loss();out(compare,true)) else out(compare,false)))')


def inputs():
    files=signed.fingerprints()
    for path in [BINDING/'check.py',BINDING/'monitor.cv',HERE/'monitor.cv',Path(__file__)]:
        files[str(path.relative_to(ROOT))]=signed.gate.digest(path)
    return files


def main():
    OUT.mkdir(parents=True,exist_ok=True)
    receipt=OUT/'receipt.json'
    receipt.unlink(missing_ok=True)
    before=inputs()
    if (HERE/'monitor.cv').read_text()!=expected_model():
        raise ValueError('The explicit-answer model differs from the reviewed base transformations')
    print('Checking the game with explicit success and failure replies',flush=True)
    game=binding.model()
    print('Checking the complete boundary crate',flush=True)
    proof=signed.gate.verus(signed.SRC,'boundary')
    jobs=int(os.environ.get('ZDR_RECEIPT_PROOF_JOBS','1'))
    if not 1<=jobs<=len(signed.SOURCE_CONTROLS):
        raise ValueError('Invalid control worker count')
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        controls=dict(pool.map(rejected,signed.SOURCE_CONTROLS))
    if before!=inputs():
        raise ValueError('Inputs changed during the replay')
    receipt.write_text(json.dumps({'schema':1,'inputs':before,'game':game,'verus':proof,
        'semantic_controls':controls,'cryptoverif_binary_sha256':signed.gate.digest(signed.TOOL),
        'default_cvl_sha256':signed.LIB_SHA},sort_keys=True,indent=2)+'\n')
    print(f'{proof["verified"]} verified, one online game query proved, eleven negative controls rejected. '
          f'{os.path.relpath(receipt, ROOT)}',flush=True)


if __name__=='__main__':
    os.environ.setdefault('RUST_MIN_STACK','67108864')
    try:
        main()
    except (OSError,ValueError,subprocess.SubprocessError) as error:
        raise SystemExit(f'Online oracle check failed: {error}')
