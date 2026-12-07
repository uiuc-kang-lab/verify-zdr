"""Verify a funded single-owner relay deadline and its public approval bound."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
LEAF = 'proof/fixed-route-approval-frontier'
ROUTE = 'proof/fixed-route-issued-service/evidence.json'
NATIVE = 'proof/native-reference-approval/evidence.json'
RECEIPT = 'proof/forwarded-offer-receipt/evidence.json'
PARENTS = {
    ROUTE: '2a1e96f44b179f5679cab45654c3eac3bbe0586d5e7e3c8e6560244c93b580ad',
    NATIVE: 'e11fe4de4cfbe815922ba02160d169d42b5ba24a532f0e607c211bbb1cc2faea',
    RECEIPT: '9e0d0e41342e6fe3bfa5d2d53665ca678f991b48cf99a4a93846635b2cd326fb',
}
MODULES = ('deadline', 'shadow', 'gap', 'archive', 'common')
SOURCE = ('assurance/security-experiment.md', 'tee/nitro/src/bin/relay.rs',
          'tee/nitro/src/bin/service.rs', 'tee/nitro/src/bin/client.rs', 'tee/nitro/src/nsm.rs',
          'proof/ideal-attestation/setup.rs', 'proof/fixed-route-issued-service/stage.py',
          'proof/fixed-route-issued-service/vectors.rs', 'proof/transparent-issued-service/runtime.py',
          'proof/transparent-issued-service/vectors.rs')
CONTROLS = {
    'fund_from_other_coordinates': ('deadline', 'reserve', 'if quote[i]>self.left[i]', 'if false'),
    'contact_after_exhaustion': ('deadline', 'dispatch', 'if !budget.reserve(quote)', 'if false'),
    'dispatch_the_wrong_owner': ('deadline', 'dispatch', 'Choice::Forward=>Action::Forward(owner)};', 'Choice::Forward=>Action::Forward(0)};'),
    'revive_after_denied_quote': ('deadline', 'step', 'if self.closed{return Result::BudgetStop;}', 'if false{return Result::BudgetStop;}'),
    'authorize_after_environment_stop': ('shadow', 'first_contact', 'if tape.len()==0 || (self.environment)(h).is_none(){Deadline{prefix:h,funded:false}}', 'if tape.len()==0 || (self.environment)(h).is_none(){Deadline{prefix:h,funded:true}}'),
    'ignore_permanent_route_stop': ('shadow', 'first_contact', 'else if !halted && credits>0 && cmd.choice is Forward', 'else if credits>0 && cmd.choice is Forward'),
    'drop_a_real_eligible_contact': ('gap', 'one', 'cut.funded {Reason::Contact}', 'cut.funded {Reason::Clear}'),
    'credit_unmapped_acceptance_for_free': ('gap', 'one', 'if x.backup.is_none(){Reason::Unassociated}', 'if x.backup.is_none(){Reason::Clear}'),
    'omit_archive_capacity': ('archive', 'fresh', 'ensures hits(xs,before)<=before.len()*limit', 'ensures hits(xs,before)==0'),
    'omit_one_protected_reply_comparison': ('common', 'same_run', 'self.same_public_driver(y),self.at_first(y,s,b,a,h,tape),', 'self.same_public_driver(y),'),
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def hashes(src):
    return {p.name: sha(p) for p in sorted(src.glob('*.rs'))}


def stage(root, work, verus):
    for path, expected in PARENTS.items():
        if sha(root / path) != expected:
            raise ValueError(f'changed parent {path}')
    parent = json.loads((root / ROUTE).read_bytes())
    route = module((root / ROUTE).with_name('stage.py'), 'original_fixed_service')
    entry, _ = route.stage(root, work, verus)
    if hashes(entry.parent) != parent['staged_sha256']:
        raise ValueError('original fixed service source stage differs')
    for name in MODULES:
        shutil.copyfile(HERE / (name + '.rs'), entry.with_name('route_' + name + '.rs'))
    with entry.open('a') as output:
        for name in MODULES:
            output.write('\npub mod route_' + name + ';\n')
    return entry, parent


def run(verus, entry, work, flags):
    cmd = [verus, '--crate-name', 'confined_boundary', '--crate-type', 'lib', '--num-threads', '1',
           '--triggers-mode', 'silent', '--rlimit', '65', '--out-dir', work, *flags, entry]
    return subprocess.run(cmd, cwd=work, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          timeout=1200, env=os.environ | {'RUST_MIN_STACK': '67108864'})


def controls(verus, entry, work):
    rejected = {}
    for label, (name, function, before, after) in CONTROLS.items():
        qualified = 'route_' + name
        path = entry.with_name(qualified + '.rs')
        original = path.read_text()
        if original.count(before) != 1:
            raise ValueError('ambiguous mutation ' + label)
        path.write_text(original.replace(before, after))
        try:
            result = run(verus, entry, work, ['--verify-only-module', qualified, '--verify-function', '*' + function])
        finally:
            path.write_text(original)
        log = result.stdout
        logical = re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied|invariant not satisfied)', log, re.M)
        verdict = re.search(r'verification results:: \d+ verified, [1-9]\d* errors?', log)
        if not result.returncode or not logical or not verdict or re.search(r'error\[E|resource limit|timed out|internal error', log, re.I):
            raise ValueError(label + '\n' + log)
        rejected[label] = qualified + '::' + function
        print('rejected ' + label, file=sys.stderr, flush=True)
    return rejected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=HERE.parents[1])
    parser.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    args = parser.parse_args()
    root, verus = args.root.resolve(), args.verus.resolve()
    with tempfile.TemporaryDirectory(prefix='fixed-route-frontier-') as tmp:
        work = Path(tmp)
        entry, previous = stage(root, work, verus)
        checked = run(verus, entry, work, ['--no-cheating'])
        match = re.search(r'^verification results:: (\d+) verified, 0 errors$', checked.stdout, re.M)
        if checked.returncode or not match or 'partial verification' in checked.stdout:
            raise ValueError(checked.stdout)
        strict = int(match[1])
        print(f'complete strict verification: {strict}', file=sys.stderr, flush=True)
        negatives = controls(verus, entry, work)
        compiled = run(verus, entry, work, ['--no-verify', '--compile'])
        if compiled.returncode:
            raise ValueError(compiled.stdout)
        results = module(HERE / 'cases.py', 'frontier_cases')
        ordinary = results.ordinary(root, HERE, work, verus, module)
        samples = results.examples()
        native = json.loads((root / NATIVE).read_bytes())
        profiles = {}
        for name in ['original', 'framed']:
            row = native['profiles'][name]
            if row['service']['sha256'] != previous['images'][name] or row['trusted_client']['sha256'] != previous['images']['client']:
                raise ValueError('client or service differs from native stock-policy receipt')
            profiles[name] = {k: row[k] for k in ['trusted_client','service','policy_sha256','deployment_sha256','model','eif','pcrs']}
        inputs = {path: sha(root / path) for path in SOURCE}
        inputs.update({LEAF + '/' + p.name: sha(p) for p in HERE.iterdir() if p.suffix in {'.py', '.md', '.rs'}})
        report = dict(schema='fixed-route-approval-frontier-v1', parents_sha256=PARENTS, inputs_sha256=inputs,
                      images=previous['images'], reference_profiles=profiles, verified_rust=hashes(entry.parent),
                      parent_modules=len(previous['staged_sha256']), strict_no_cheating=strict, semantic_controls=negatives,
                      examples=samples, ordinary=ordinary, scope=results.SCOPE, tools_sha256=previous['tools_sha256'],
                      rustc_sha256=previous['rustc_sha256'], production_tree_sha256=previous['production_tree_sha256'])
        if sha(Path(subprocess.check_output(['rustup','which','rustc'], text=True).strip())) != report['rustc_sha256']:
            raise ValueError('Rust compiler changed')
        print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == '__main__':
    main()
