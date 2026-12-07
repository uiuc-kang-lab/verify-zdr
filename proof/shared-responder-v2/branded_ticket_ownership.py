"""Compile the mixed-loan call in the same deterministic native fixture that passed."""
import json
import subprocess
from pathlib import Path


def reject_mixed_loans(cargo, build, *, env=None):
    path = Path(cargo) / 'vectors.rs'
    source = path.read_text()
    accepted = 'same_run(&right,&right);'
    rejected = 'same_run(&left,&right);'
    if source.count(accepted) != 1 or rejected in source:
        raise ValueError('different nested ticket loan fixture')
    try:
        path.write_text(source.replace(accepted, rejected))
        result = subprocess.run([*build, '--message-format=json'], cwd=cargo, env=env, text=True, capture_output=True)
    finally:
        path.write_text(source)
    errors = [item['message'] for line in result.stdout.splitlines()
              if (item := json.loads(line)).get('reason') == 'compiler-message' and item['message']['level'] == 'error']
    # Invariance constrains both the mixed call and the inner generative loan.
    # rustc can report either ownership edge first. Require the actual mixed call.
    primary = [
        [row['text'].strip() for span in item['spans'] if span['is_primary'] and Path(span['file_name']).name == path.name
         for row in span['text']]
        for item in errors
    ]
    right_loan = 'let right=issue(d,&mut second.borrow_roster(&mut roster));'
    if not result.returncode or not errors or any((e.get('code') or {}).get('code') != 'E0521' for e in errors
            ) or not any(rejected in lines for lines in primary) or any(
                not lines or any(line not in (right_loan, rejected) for line in lines) for lines in primary):
        raise ValueError('mixed-loan call has a different compiler outcome ' +
                         repr([(e['message'], e['spans']) for e in errors]) + result.stderr[-1000:])
    return 'mix_real_loans_with_identical_ticket_bytes'
