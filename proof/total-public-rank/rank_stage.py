"""Stage the original common driver and the checked physical-reader application."""
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import sys

HERE = Path(__file__).resolve().parent
PARENT = 'proof/stopped-reader-schedule-loss/evidence.json'
PIN = 'f8e9bb1754dc91a146d15842991f6d2c0aedcffd8458f9ba6cb8e6c6cdabc725'

def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def require(ok, message):
    if not ok:
        raise ValueError(message)

def prerequisites(root, verus):
    folder = (root / PARENT).parent
    require(digest(folder/'evidence.json') == PIN, 'physical-reader receipt changed')
    original = json.loads((folder/'evidence.json').read_bytes())
    for key in ('parents_sha256', 'inputs_sha256'):
        for name, value in original[key].items():
            require(digest(root/name) == value, 'different physical-reader input '+name)
    sys.path.insert(0, str(folder))
    spec = importlib.util.spec_from_file_location('physical_reader_parent', folder/'check.py')
    parent = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parent)
    records = parent.read(root, verus)
    return original, parent, records

def extend(entry, original, full):
    field='staged_application_sha256' if full else 'staged_executable_sha256'
    require(digest(entry)==original[field], 'different original crate')
    if full:
        lift=entry.with_name('lift.rs')
        require(digest(lift)=='55a1d38abb5d2ebeb17b41029b1c6704cf6e277a03d22ae552931af966b60343', 'different predecessor expectation lemma')
        first='proof fn equal_positive<X>'
        source_text=lift.read_text()
        tail='\n}\n}\n'
        require(source_text.count(first)==1 and source_text.endswith(tail), 'unexpected predecessor module')
        prefix,old=source_text.split(first)
        revised=(HERE/'lift_stability.rs').read_text().strip()
        signature=(first+old).split('\n{',1)[0]
        require(revised.split('\n{',1)[0]==signature, 'predecessor lemma statement changed')
        lift.write_text(prefix+revised+tail)
        # Place the theorem in a Rust child module. It can then reuse the original
        # private per-ticket lemma without changing its definition or visibility.
        source=entry.with_name('reader_application.rs')
        require(digest(source)==original['inputs_sha256']['proof/stopped-reader-schedule-loss/application.rs'],
                'different original application theorem')
        text=source.read_text()
        require(text.endswith('\n}\n'), 'unexpected application module tail')
        source.write_text(text[:-2]+'include!("wide_application.rs");\n}\n')
        shutil.copyfile(HERE/'application.rs',entry.with_name('wide_application.rs'))
    shutil.copyfile(HERE/'rank.rs',entry.with_name('wide_rank.rs'))
    with entry.open('a') as out:
        out.write('\ninclude!("wide_rank.rs");\n')
