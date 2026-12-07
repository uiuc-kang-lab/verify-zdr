#!/usr/bin/env python3
"""Check the run-wide one-pass observer theorem and its sequential packet specialization."""
import argparse
from copy import deepcopy
from fractions import Fraction
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import incremental_observer_budget as budget
import incremental_stop_check as inc

base = inc.base
HERE, ROOT = base.HERE, base.ROOT
SOURCE = HERE / 'incremental_observer_budget.rs'
SELECTED = {
    HERE / 'incremental_stop_evidence.json': 'e63b31352b9fdc97ca878c2e962168af7708cb0c9a744bc9d01883c6daac11f9',
    base.NOISE / 'sequential_packet_calculator_evidence.json': 'd2c322a4a43aacecde7f870f96043ca881bf4ac2c02137865fbccf7d1587c3cb',
}
ENTRY = inc.ENTRY + 'include!("budget.rs");\n'
CONTROLS = (
    ('skip_empty_invocations', 'class_bound', 'calls, calls+n, 0nat', 'calls, n, 0nat'),
    ('drop_later_votes', 'class_bound', 'n, calls]', 'n, if calls>0 {1nat} else {0nat}]'),
    ('reset_tokens', 'class_bound', 'tokens(xs.drop_last()) + xs.last().cut.seen.len()', 'xs.last().cut.seen.len()'),
    ('free_optional_probes', 'class_bound', 'if probe { n } else { 0nat }', 'if probe { 0nat } else { 0nat }'),
    ('allow_overpriced_calls', 'class_bound', '#[trigger] x.unit_cost[i] <= prices[i]', '#[trigger] x.unit_cost[i]'),
    ('omit_remaining_work', 'runtime', 'other_upper + allowance(caps(calls,n,probe),prices,7)<=cutoff',
                                      'allowance(caps(calls,n,probe),prices,7)<=cutoff'),
)


def rejection(call, message):
    try:
        call()
    except ValueError as exc:
        if message in str(exc):
            return str(exc)
        raise
    raise ValueError('accepted invalid input for ' + message)


def fixture(records):
    cuts = records['archived_and_synthetic']['max/honest']
    names = ['empty', 'partial', 'byte_1a']
    actual = {key: sum(cuts[name]['incremental'][key] for name in names) for key in budget.CLASSES}
    tokens = sum(cuts[name]['seen'] for name in names)
    if (tokens, actual['compile'], actual['predicate'], actual['scan_visit'], actual['payload_read'],
            actual['vote']) != (126, 3, 129, 126, 122, 3):
        raise ValueError('different archived invocations or units')
    spec = {'schema': budget.SCHEMA, 'invocation_cap': len(names), 'total_token_cap': tokens,
            'payload_probe_possible': True, 'unit_upper': dict.fromkeys(budget.CLASSES, '1/2'),
            'remaining_adversary_environment_upper': '7/3'}
    # Repay the same token whenever a new monitor observes it.
    report = budget.price(spec)
    if (any(actual[k] > report['caps'][k] for k in actual) or
            Fraction(report['monitor_upper']) != Fraction(513, 2) or
            Fraction(report['adversary_environment_upper']) != Fraction(1553, 6)):
        raise ValueError('wrong run-wide workload')
    model, _ = budget.sequential.prepare('runtime', 2, 2, 3, 4, '1')
    unchanged = deepcopy(model)
    result = budget.evaluate(spec, model)
    exact = deepcopy(model)
    exact['operation_cost']['time']['upper'] = '1553/6'
    reference = budget.sequential.evaluate(exact)
    if model != unchanged or result['sequential_runtime'] != reference or len(reference['runtime_upper']) != 35:
        raise ValueError('changed signed runtime aliases, sequential scope or input')
    retained = deepcopy(model)
    retained['operation_cost']['time'] = {'lower': '1/7', 'upper': '300'}
    if budget.evaluate(spec, retained)['sequential_runtime'] != budget.sequential.evaluate(retained):
        raise ValueError('changed predeclared interval')
    errors = {}
    for label, update, expected in (
            ('wrong_adapter', {'schema': 'rescan'}, 'one-pass Matches'),
            ('negative_calls', {'invocation_cap': -1}, 'nonnegative integer'),
            ('boolean_tokens', {'total_token_cap': True}, 'nonnegative integer'),
            ('nonboolean_probe', {'payload_probe_possible': 0}, 'boolean'),
            ('missing_price', {'unit_upper': {}}, 'upper prices'),
            ('negative_remainder', {'remaining_adversary_environment_upper': '-1'}, 'nonnegative')):
        errors[label] = rejection(lambda: budget.price(spec | update), expected)
    for label, interval, expected in (('contradictory_lower', {'lower': '500', 'upper': None}, 'below'),
                                       ('insufficient_upper', {'lower': '1/7', 'upper': '200'}, 'exceed')):
        changed = deepcopy(model)
        changed['operation_cost']['time'] = interval
        errors[label] = rejection(lambda: budget.evaluate(spec, changed), expected)
    changed = deepcopy(model)
    changed['domain']['program_caps']['maximum_scheduler_commands'] += 1
    errors['changed_driver'] = rejection(lambda: budget.evaluate(spec, changed), 'different full program')
    unselected, _ = budget.sequential.prepare('risk', 2, 2, 3, 4)
    errors['risk_as_runtime'] = rejection(lambda: budget.evaluate(spec, unselected), 'runtime template')
    for c, n, probe in ((0, 0, False), (5, 0, True), (1, 4, False), (2**65, 2**68, True)):
        result_caps = budget.price(spec | {'invocation_cap': c, 'total_token_cap': n, 'payload_probe_possible': probe})['caps']
        if list(result_caps.values()) != [c, c+n, 0, n, n if probe else 0, n, c]:
            raise ValueError('boundary cost formula differs')
    return {'archive': 'max/honest', 'independent_monitor_invocations': names, 'observed_work': actual,
            'budget': spec, 'observer': report, 'sequential_domain_sha256': reference['domain_sha256'],
            'runtime_alias_sha256': budget.sequential.risk.digest(reference['runtime_upper']),
            'runtime_aliases': len(reference['runtime_upper']), 'time_interval_used': result['time_interval_used'],
            'retained_interval': retained['operation_cost']['time'], 'input_controls': errors}


def verify(w, verifier):
    tools, _ = inc.inherited(verifier)
    for path, frozen in SELECTED.items():
        if base.sha(path) != frozen:
            raise ValueError('changed selected receipt ' + path.name)
        record = json.loads(path.read_bytes())
        for name, expected in (record['parents_sha256'] | record['inputs_sha256']).items():
            if base.sha(ROOT / name) != expected:
                raise ValueError('changed selected input ' + name)
    entry, local = w / 'lib.rs', w / 'budget.rs'
    entry.write_text(ENTRY)
    for src, name in ((base.MONITOR,'monitor.rs'), (base.RUNTIME,'pricing.rs'), (base.SOURCE,'cost.rs'),
                      (inc.SOURCE,'incremental_stop.rs'), (SOURCE,'budget.rs')):
        shutil.copyfile(src, w / name)
    cmd = [verifier, '--num-threads', '1', '--triggers-mode', 'silent', '--crate-type', 'lib', '--out-dir', w]
    _, log = base.run([*cmd, '--no-cheating', entry], w)
    count = re.search(r'^verification results:: (\d+) verified, 0 errors\s*$', log, re.M)
    if not count or 'partial verification' in log:
        raise ValueError('incomplete strict verifier result\n' + log)
    controls = {}
    source = local.read_text()
    for name, target, old, new in CONTROLS:
        if source.count(old) != 1:
            raise ValueError('ambiguous mutation ' + name)
        local.write_text(source.replace(old,new))
        try:
            rc, log = base.run([*cmd, '--verify-only-module', 'observer_budget', '--verify-function', '*'+target, entry], w, False)
        finally:
            local.write_text(source)
        diagnostic = re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)$', log, re.M)
        if not rc or not diagnostic or 'budget.rs:' not in log or re.search(r'error\[E|rlimit|timed? ?out|timeout|internal error',log,re.I):
            raise ValueError('expected proof failure for '+name+'\n'+log)
        controls[name] = diagnostic[1]
    inputs = (Path(__file__).resolve(), SOURCE, HERE/'incremental_observer_budget.py', HERE/'incremental_observer_budget.md',
              inc.SOURCE, HERE/'incremental_stop_check.py', HERE/'check_stop_observer_cost.py', base.RUNTIME,
              base.NOISE/'sequential_packet_calculator.py', HERE/'setup_population_certificate_data.py')
    return {'parents_sha256': {base.relative(p): pin for p,pin in SELECTED.items()},
            'inputs_sha256': {base.relative(p): base.sha(p) for p in inputs}, 'tools_sha256': tools,
            'staged_entry_sha256': base.sha(entry), 'strict_joint_observer_and_budget': int(count[1]),
            'semantic_controls': controls, 'archive_and_sequential_runtime': fixture(json.loads(next(iter(SELECTED)).read_bytes()))}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    args = parser.parse_args()
    if not args.verus:
        parser.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='incremental-observer-budget-') as work:
        print(json.dumps(verify(Path(work), args.verus.resolve()), sort_keys=True, indent=2))
