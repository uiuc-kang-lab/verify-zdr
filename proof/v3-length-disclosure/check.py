"""Replay the V3 prepare and submit operations inside the original private coordinator."""
import argparse
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PARENT = '9e23f2fca654197a4f5fb891c5e3f83573085221'


def replay(work, exports):
    root = work / 'source'
    root.mkdir()
    history = Path(os.environ.get('ZDR_HISTORICAL_SOURCE', ROOT)).resolve()
    archive = ['git', '-c', f'safe.directory={history}', '-C', history, 'archive', PARENT,
               'src', 'models/tokenizer', 'proof', 'tee/boundary/src', 'tee/producer/src',
               'tee/nitro/src', 'tee/src']
    with subprocess.Popen(archive, stdout=subprocess.PIPE) as packed:
        subprocess.run(['tar', '-xC', root], stdin=packed.stdout, check=True)
        if packed.wait():
            raise ValueError('cannot reconstruct the original coordinator')
    article = root / 'proof/causal-ideal-submission'
    sys.path.insert(0, str(article))
    spec = importlib.util.spec_from_file_location('submission_checker', article / 'check.py')
    base = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(base)
    verus = Path(os.environ['ZDR_VERUS']).resolve()
    base.guards(root, verus)
    parent = base.imports(root)
    boundary, producer = base.stage(root, work, parent)
    baseline = json.loads((article / 'evidence.json').read_bytes())
    for entry, key in [(boundary, 'staged_boundary_sha256'), (producer, 'staged_producer_sha256')]:
        if {p.relative_to(entry.parent).as_posix(): base.sha(p) for p in entry.parent.rglob("*.rs")} != baseline[key]:
            raise ValueError(f'changed {key}')
    module = producer.with_name('ideal_private_completion.rs')
    addition = (HERE / 'disclosure.rs').read_text()
    prefix = module.read_text() + '\n'
    module.write_text(prefix + addition)
    manifest = ROOT / 'proof/shared-responder-v2/joined-private-dependencies.json'
    qualified = json.loads(manifest.read_bytes())
    dependencies = {}
    for crate, alias in [('confined_inference', 'inference'), ('tokenizer_std_specs', 'std')]:
        for name, dest in [(crate + '.vir', alias + '.vir'), ('lib' + crate + '.rlib', 'lib' + crate + '.rlib')]:
            source = (exports / name).resolve()
            dependencies[name] = base.sha(source)
            if dependencies[name] != qualified[name]:
                raise ValueError(f'unqualified model dependency {name}')
            (work / dest).symlink_to(source)
    counts, _, flags = base.articles(root, work, verus, parent, boundary, producer)
    flags.remove('--no-cheating')
    controls = [
        ('prepare_v3', 'record_bytes:held.pending.value.record.len()', 'record_bytes:held.pending.length'),
        ('prepare_v3', 'address:gate.address', 'address:(0,0)'),
        ('submit', 'if choice.record_bytes!=self.held.pending.value.record.len()', 'if false'),
    ]
    try:
        for function, before, after in controls:
            module.write_text(prefix + base.only(addition, before, after))
            base.run([*flags, '--verify-only-module', 'ideal_private_completion::v3',
                      '--verify-function', '*' + function, producer], work, False)
    finally:
        module.write_text(prefix + addition)
    return {'parent_commit': PARENT, 'parent_receipt_sha256': base.sha(article / 'evidence.json'),
            'article_sha256': base.sha(HERE / 'disclosure.rs'), 'checker_sha256': base.sha(Path(__file__)),
            'model_exports_sha256': dependencies, 'strict_verus': counts, 'rejected_changes': ['request_length', 'wrong_recipient', 'unchecked_choice']}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('model_exports', type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as directory:
        print(json.dumps(replay(Path(directory), args.model_exports), indent=2, sort_keys=True))
