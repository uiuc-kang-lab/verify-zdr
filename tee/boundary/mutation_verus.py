"""Run a full strict boundary baseline or an identified mutation obligation."""
import os
from pathlib import Path
import re
import subprocess


SUMMARY = re.compile(r'^verification results:: (\d+) verified, (\d+) errors?', re.M)
DIAGNOSTIC = re.compile(
    r'^error: (?:assertion failed|postcondition not satisfied|precondition not satisfied|'
    r'requires not satisfied|(?:loop )?invariant not satisfied[^\n]*|possible arithmetic underflow/overflow)'
    r'[^\n]*\n\s*--> ([^\n]+):\d+:\d+[ \t]*$',
    re.M,
)


def verify(source, *, module=None, function=None):
    command = [os.environ['ZDR_VERUS'], '--crate-type', 'lib', '--triggers-mode', 'silent']
    if module is None:
        command.append('--no-cheating')
    else:
        command.extend(['--verify-only-module', module, '--verify-function', function])
    return subprocess.run(
        [*command, str(source / 'lib.rs')], text=True, stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT, env=dict(os.environ, RUST_MIN_STACK='67108864'),
    )


def baseline_passed(result):
    counts = SUMMARY.search(result.stdout)
    return result.returncode == 0 and counts is not None and int(counts[1]) > 0 and int(counts[2]) == 0


def rejected(result, path):
    counts = SUMMARY.search(result.stdout)
    return (result.returncode != 0 and counts is not None and int(counts[2]) > 0
            and str(Path(path)) in DIAGNOSTIC.findall(result.stdout)
            and not re.search(r'rlimit|resource limit|timed? ?out|timeout|error\[E\d+\]', result.stdout, re.I))
