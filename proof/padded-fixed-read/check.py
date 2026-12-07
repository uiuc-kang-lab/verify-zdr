"""Check the exact consumed prefix at a padded read boundary."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
QUALIFICATION = HERE.parent / 'padded-packet-submission/evidence.json'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check(exports, work):
    pins = json.loads(QUALIFICATION.read_bytes())
    verus = Path(os.environ['ZDR_VERUS']).resolve()
    for directory, hashes in [(exports, pins['confined_boundary_exports']), (verus.parent, pins['tools_sha256'])]:
        for filename, expected in hashes.items():
            if sha(directory / filename) != expected:
                raise ValueError(filename)
    source = HERE / 'reader.rs'
    article = work / 'reader.rs'
    article.write_bytes(source.read_bytes())
    def run(extra):
        return subprocess.run([verus, '--crate-type', 'lib', '--num-threads', '1', '--triggers-mode', 'silent',
            '--extern', f'confined_boundary={exports}/libconfined_boundary.rlib',
            '--import', f'confined_boundary={exports}/confined_boundary.vir', *extra, article],
            cwd=work, text=True, capture_output=True, timeout=180)
    positive = run(['--compile', '--no-cheating'])
    count = re.search(r'verification results:: (\d+) verified, 0 errors', positive.stdout)
    if positive.returncode or not count:
        raise RuntimeError(positive.stderr + positive.stdout)
    original = source.read_text()
    controls = {'accept_short_read': ('    complete\n}', '    true\n}'),
                'skip_read': ('let complete=io.read_exact(wire);', 'let complete=true;')}
    for label, (before, after) in controls.items():
        if original.count(before) != 1:
            raise ValueError(label)
        article.write_text(original.replace(before, after))
        failed = run(['--no-cheating'])
        if failed.returncode != 1 or not re.search(r'^error: (assertion failed|postcondition not satisfied)', failed.stderr, re.M):
            raise RuntimeError(label + failed.stderr + failed.stdout)
    return {'verified': int(count[1]), 'rejected_changes': list(controls), 'inputs_sha256':
            {str(p.relative_to(ROOT)):sha(p) for p in [source, HERE / 'check.py', QUALIFICATION]}}


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(sys.argv[1]).resolve(), Path(work)), sort_keys=True, indent=2))
