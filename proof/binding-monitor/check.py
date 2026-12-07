#!/usr/bin/env python3
"""Check the shared attestation loss game and its finite application coupling."""
from concurrent.futures import ThreadPoolExecutor
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = Path(os.environ.get('ZDR_PROOF_OUTPUT', ROOT / 'target/binding-monitor'))
spec = importlib.util.spec_from_file_location('signed',HERE.parent/'signed-report/check.py')
signed = importlib.util.module_from_spec(spec)
spec.loader.exec_module(signed)
signed.OUT = signed.gate.OUT = OUT

MODEL_CONTROLS = {
    'compare-only-one-input': ('H256(h256,x)=H256(h256,y)','H256(h256,x)=H256(h256,x)'),
    'verify-unrelated-message': ('check(H(hk,inp),pk,s)','check(H(hk,unrelated),pk,s)'),
    'expose-leaf-seed': ('out(leaf,pk);','out(leaf,(pk,seed));'),
}
signed.SOURCE_CONTROLS = {
    'skip-outer-binding-comparison': ('binding_monitor','if x!=y {Reason::Game(Query::Compare(x,y))}',
        'if false {Reason::Game(Query::Compare(x,y))}','binding_monitor','classify'),
    'skip-inner-deployment-comparison': ('binding_monitor','else if u!=v {Reason::Game(Query::Compare(u,v))}',
        'else if false {Reason::Game(Query::Compare(u,v))}','binding_monitor','classify'),
    'verify-different-message': ('binding_monitor','else if !prior(arc,raw) {Reason::Game(Query::Verify(raw))}',
        'else if !prior(arc,raw) {Reason::Game(Query::Verify(Raw {leaf:raw.leaf,input:Seq::empty(),signature:raw.signature}))}',
        'binding_monitor','classify'),
    'skip-unauthorized-receipt': ('binding_experiment','else if e.receipt && !e.owner {','else if e.receipt && e.owner {',
        'binding_experiment','detect'),
    'charge-clean-run': ('binding_experiment','game:prev.game+if found && k is Signed && k->Signed_0 is Game {w}',
        'game:prev.game+if !found || (k is Signed && k->Signed_0 is Game) {w}',
        'binding_experiment','reduction'),
    'use-future-signing-entries': ('binding_game','->Tables {tables(c.take(i))}','->Tables {tables(c)}',
        'binding_game','late_signing'),
    'discard-unmatched-query-weight': ('binding_game','unmatched:prev.unmatched+if missed {w}',
        'unmatched:prev.unmatched+if missed {0nat}', 'binding_game','coupled'),
}


def model():
    version = subprocess.check_output([str(signed.TOOL),'-help'],text=True,stderr=subprocess.STDOUT).splitlines()[0]
    if not version.startswith('Cryptoverif 2.13.') or signed.gate.digest(signed.LIB) != signed.LIB_SHA:
        raise ValueError('Unexpected CryptoVerif version or standard library')
    path = HERE/'monitor.cv'
    good, digest = signed.game('monitor',path)
    prefix = 'RESULT Proved event(loss) ==> false up to probability '
    results = [line[len(prefix):] for line in good.splitlines() if line.startswith(prefix)]
    if (len(results)!=1 or 'All queries proved.' not in good or 'RESULT Could not prove' in good
            or sorted(results[0].split(' + '))!=sorted(['Psha384(time_4)','Psha384(time_3)',
                'Nleaf * Psign(time_2, Nissue)','2 * Nleaf^2 * Pkeycoll','Psha256(time_1)'])):
        raise ValueError('Unexpected joint probability bound')
    times = dict(re.findall(r'^RESULT (time_\d+) = (.+)$',good,re.M))
    if set(times)!={'time_1','time_2','time_3','time_4'}:
        raise ValueError('Missing running-time definitions')
    controls = {}
    with tempfile.TemporaryDirectory(prefix='zdr-binding-model-') as d:
        for name,(old,new) in MODEL_CONTROLS.items():
            altered=Path(d)/(name+'.cv')
            altered.write_text(signed.replace(path.read_text(),old,new))
            bad,controls[name]=signed.game(name,altered)
            if 'RESULT Could not prove event(loss) ==> false.' not in bad or 'All queries proved.' in bad:
                raise ValueError(f'Altered game did not lose its query: {name}')
    return {'bound':results[0],'time_definitions':times,'version':version,'log_sha256':digest,'controls':controls}


def inputs():
    before=signed.fingerprints()
    for p in [HERE/'monitor.cv',Path(__file__)]:
        before[str(p.relative_to(ROOT))]=signed.gate.digest(p)
    return before


def main():
    OUT.mkdir(parents=True,exist_ok=True)
    receipt=OUT/'receipt.json'
    receipt.unlink(missing_ok=True)
    before=inputs()
    print('Checking the joint signing and raw SHA-256 collision monitor',flush=True)
    cv=model()
    print('Verifying the complete source boundary',flush=True)
    good=signed.gate.verus(signed.SRC,'boundary')
    jobs=int(os.environ.get('ZDR_RECEIPT_PROOF_JOBS','1'))
    if not 1<=jobs<=len(signed.SOURCE_CONTROLS):
        raise ValueError('Invalid control worker count')
    with ThreadPoolExecutor(max_workers=jobs) as pool:
        rejected=dict(pool.map(signed.rejected,signed.SOURCE_CONTROLS))
    if inputs()!=before:
        raise ValueError('Inputs changed during replay')
    receipt.write_text(json.dumps({'schema':1,'inputs':before,'game':cv,'verus':good,'semantic_controls':rejected,
        'cryptoverif_binary_sha256':signed.gate.digest(signed.TOOL),'default_cvl_sha256':signed.LIB_SHA},
        indent=2,sort_keys=True)+'\n')
    print(f'{good["verified"]} verified, one joint query proved, ten negative controls rejected. '
          f'{os.path.relpath(receipt, ROOT)}',flush=True)


if __name__=='__main__':
    os.environ.setdefault('RUST_MIN_STACK','67108864')
    try:
        main()
    except (OSError,ValueError,subprocess.SubprocessError) as error:
        raise SystemExit(f'Binding monitor check failed: {error}')
