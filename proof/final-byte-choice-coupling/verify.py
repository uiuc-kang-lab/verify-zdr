"""Compile the verified comparison and require semantic failures in mutated copies."""
from pathlib import Path
import re
import shutil
import subprocess
from projection import digest, must

HERE = Path(__file__).resolve().parent
LIB = '''use vstd::prelude::*;
mod finite_oracle;
use finite_oracle::{Law, expectation};
include!("stopped_public_observer.rs");
include!("coupling.rs");
'''
STAGED = ('tee/boundary/src/finite_oracle.rs', 'proof/ideal-attestation/stopped_public_observer.rs')
CONTROLS = [
    ('omit_eof', 'certify', 'while i < 257', 'while i < 256'),
    ('ignore_terminal_report', 'certify', '!same(&x.terminal,&y.terminal)', 'false'),
    ('select_last_octet_for_eof', 'branch_shape', '_ => 256int', '_ => 255int'),
    ('publish_summary_before_watched_suffix', 'branch_shape',
     'observed(row.word@)\n                + seq![Item{token:Event::Terminal(row.terminal@),terminal:true}]',
     'seq![Item{token:Event::Terminal(row.terminal@),terminal:true}] + observed(row.word@)'),
]

def command(args, work, *, expect_success=True):
    proc = subprocess.run(args, cwd=work, text=True, capture_output=True, timeout=240)
    output = proc.stdout + proc.stderr
    if expect_success:
        must(proc.returncode == 0, output)
    return proc.returncode, output


def verify(root, work, verus):
    for name in STAGED:
        shutil.copyfile(root / name, work / Path(name).name)
    shutil.copyfile(HERE/'coupling.rs', work/'coupling.rs')
    (work/'lib.rs').write_text(LIB)
    flags = [verus, '--crate-type', 'lib', '--crate-name', 'last_byte_law', '--edition', '2021',
             '--num-threads', '1', '--triggers-mode', 'silent', '--out-dir', work]
    _, log = command([*flags, '--no-cheating', '--compile', work/'lib.rs'],work)
    result = re.search(r'^verification results:: (\d+) verified, 0 errors$',log,re.M)
    must(result is not None and 'partial verification' not in log, log)
    workfile = work/'coupling.rs'
    original = workfile.read_text()
    negatives = {}
    for label, method, before, after in CONTROLS:
        must(original.count(before)==1, 'changed control '+label)
        workfile.write_text(original.replace(before, after))
        rc, log = command([*flags,'--verify-only-module','last_byte','--verify-function','*'+method,work/'lib.rs'],
                          work,expect_success=False)
        must(rc != 0 and re.search(r'^error: (assertion failed|postcondition not satisfied|invariant not satisfied)',log,re.M)
             and re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log)
             and not re.search(r'timed out|resource limit|internal error|error\[E', log,re.I), label+'\n'+log)
        negatives[label]=method
    workfile.write_text(original)
    command(['rustc','--edition=2021','--extern',f'last_byte_law={work}/liblast_byte_law.rlib','-L',
             f'dependency={verus.parent}','-o',work/'compare',HERE/'compare.rs'], work)
    return int(result[1]), negatives, {name:digest((root/name).read_bytes()) for name in STAGED}
