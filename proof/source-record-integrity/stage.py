"""Stage the two parent proofs over an identical numerical transport."""
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
ENDPOINT = HERE.parent / 'active-record-exchange'
GAME = HERE.parent / 'causal-record-authentication'
MODULES = {'ledger.rs': 'source_record_ledger', 'integrity.rs': 'source_record_integrity'}


def extend(lib):
    if not all(lib.with_name(name + '.rs').is_file() for name in
               ('active_record_exchange', 'causal_record_authentication')):
        raise ValueError('both checked parent articles must be present')
    for filename, name in MODULES.items():
        target = lib.with_name(name + '.rs')
        if target.exists():
            raise ValueError('duplicate article ' + name)
        shutil.copyfile(HERE / filename, target)
        with lib.open('a') as out:
            out.write('\n#[cfg(verus_keep_ghost)] pub mod ' + name + ';\n')
    return lib


def stage(work):
    lib = runpy.run_path(str(ENDPOINT / 'stage.py'))['stage'](work)
    runpy.run_path(str(GAME / 'stage.py'))['extend'](lib)
    return extend(lib)
