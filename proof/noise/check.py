#!/usr/bin/env python3
"""Run the pinned local computational NK proof and source-bound regression gate.

No network/bootstrap is performed here. A successful unsigned receipt is local
regression evidence, not an attestation or a proof of the verifier itself.
"""
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
OUT = ROOT / 'target/noise'
TOOL = ROOT / '.tools/formal/cryptoverif2.13/cryptoverif'
LIBRARY = ROOT / '.tools/formal/cryptoverif2.13/examples/noiseNK/mylib.cvl'
LOCK = json.loads((HERE / 'tools.lock.json').read_text())
ARGS = 'E_i_pub, payload1, payload1_enc, E_r_pub, payload2, payload2_enc, T_r_recv, T_r_send, counter, ciphertext, plaintext'
TARGETS = {
    'bit_secrecy': 'bit secrecy of secret_bit',
    'initiator_receives': f'inj-event(rcvd_msg_initiator({ARGS})) ==> inj-event(sent_msg_responder({ARGS}))',
    'responder_receives': f'inj-event(rcvd_msg_responder({ARGS})) ==> inj-event(sent_msg_initiator({ARGS}))',
}

CONTEXT_ARGS = 'S_r_context, prologue_context, ' + ARGS
CONTEXT_TARGETS = {
    'bit_secrecy': 'bit secrecy of secret_bit',
    'initiator_receives': f'inj-event(rcvd_msg_initiator({CONTEXT_ARGS})) ==> inj-event(sent_msg_responder({CONTEXT_ARGS}))',
    'responder_receives': f'inj-event(rcvd_msg_responder({CONTEXT_ARGS})) ==> inj-event(sent_msg_initiator({CONTEXT_ARGS}))',
}


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def fingerprint():
    selected = set()
    for directory in [HERE, ROOT / 'tee/src', ROOT / 'tee/boundary/src', ROOT / 'tee/vendor/snow/src']:
        for path in directory.rglob('*'):
            if path.is_file() and not any(x in path.parts for x in ('target', '__pycache__')):
                selected.add(path)
    for path in ['tee/Cargo.toml', 'tee/Cargo.lock', 'tee/boundary/Cargo.toml',
                 'tee/vendor/snow/Cargo.toml', 'tee/vendor/snow/build.rs', 'scripts/env.sh']:
        selected.add(ROOT / path)
    selected.update((TOOL, LIBRARY))
    return {str(path.relative_to(ROOT)): digest(path) for path in sorted(selected)}


def proven_targets(output, targets=TARGETS):
    result = {}
    for line in output.splitlines():
        if not line.startswith('RESULT Proved '):
            continue
        statement, separator, bound = line.removeprefix('RESULT Proved ').partition(' up to probability ')
        if not separator or not bound.strip():
            raise ValueError('Proved result has no computational bound')
        query = statement.split('; ', 1)[-1]
        names = [name for name, target in targets.items() if target == query]
        if len(names) != 1 or names[0] in result:
            raise ValueError(f'Unexpected or duplicate proof query: {query}')
        result[names[0]] = bound
    return result


def require_complete(output, targets=TARGETS):
    result = proven_targets(output, targets)
    if set(result) != set(targets):
        raise ValueError(f'Missing expected query: {set(targets) - set(result)}')
    if output.splitlines().count('All queries proved.') != 1:
        raise ValueError('Missing unique completed proof summary')
    if 'RESULT Could not prove' in output or '\nError:' in output:
        raise ValueError('Unproved query or verifier error')
    return result


def reject_output_mutations(output, targets=TARGETS):
    checks = {}
    proved_lines = [x for x in output.splitlines() if x.startswith('RESULT Proved ')]
    altered = {f'omitted_{i}': output.replace(line + '\n', '', 1) for i, line in enumerate(proved_lines)}
    altered['unproved_query'] = output + '\nRESULT Could not prove bit secrecy of secret_bit.\n'
    altered['summary_only'] = 'All queries proved.\n'
    altered['noninjective_authentication'] = output.replace('inj-event(rcvd_msg_responder(', 'event(rcvd_msg_responder(')
    for name, broken in altered.items():
        try:
            require_complete(broken, targets)
        except ValueError:
            checks[name] = 'rejected'
        else:
            raise ValueError(f'Checker accepted malformed proof output: {name}')
    return checks


def run(args, log, *, cwd=ROOT, env=None):
    start = time.monotonic()
    with log.open('w') as stream:
        completed = subprocess.run(list(map(str, args)), cwd=cwd, env=env,
                                   stdout=stream, stderr=subprocess.STDOUT, timeout=600)
    if completed.returncode:
        raise ValueError(f'Command failed ({completed.returncode}); see {os.path.relpath(log, ROOT)}')
    return {'command': list(map(str, args)), 'seconds': round(time.monotonic()-start, 3),
            'log': os.path.relpath(log, ROOT), 'sha256': digest(log)}


def proof(model, name):
    log = OUT / f'{name}.log'
    artifact = OUT / f'{name}.proof.txt'
    artifact.unlink(missing_ok=True)
    record = run([TOOL, '-lib', LIBRARY.with_suffix(''), '-o', OUT,
                  '-oproof', artifact, model], log)
    record['proof_artifact'] = str(artifact.relative_to(ROOT))
    record['proof_sha256'] = digest(artifact)
    # -oproof redirects the RESULT statements and time aliases into this file;
    # stdout still reports progress and a summary, but is not the proof body.
    return record, artifact.read_text()


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    receipt_path = OUT / 'check-receipt.json'
    receipt_path.unlink(missing_ok=True)
    start = time.monotonic()
    os.environ.setdefault('RUST_MIN_STACK', '67108864')
    if not TOOL.is_file() or not LIBRARY.is_file():
        raise ValueError('Local proof tools missing: run python3 proof/noise/bootstrap.py explicitly first')
    for relative in ['.tools/formal/cryptoverif2.13/examples/noiseNK/mylib.cvl', 'proof/noise/upstream/NK-PRFODH.cv']:
        if digest(ROOT / relative) != LOCK['reference_hashes'][relative]:
            raise ValueError(f'Pinned proof source/library changed: {relative}')
    version = subprocess.check_output([TOOL, '-help'], text=True).splitlines()[0]
    if not version.startswith('Cryptoverif 2.13.'):
        raise ValueError(f'Unexpected verifier version: {version}')
    before = fingerprint()
    subprocess.run([sys.executable, HERE / 'prepare.py', '--check'], check=True)
    subprocess.run([sys.executable, HERE / 'prepare_contexts.py', '--check'], check=True)
    print('Noise: proving upstream baseline and one-shot production-profile model', flush=True)
    baseline, baseline_output = proof(HERE / 'upstream/NK-PRFODH.cv', 'upstream-baseline')
    baseline['queries'] = require_complete(baseline_output)
    adapted, output = proof(HERE / 'NK-zdr.cv', 'nk-zdr')
    adapted['queries'] = require_complete(output)
    # Preserve all exact probability expressions and every referenced time alias.
    bounds_path = OUT / 'computational-bounds.txt'
    bounds_path.write_text('\n'.join(x for x in output.splitlines() if x.startswith('RESULT ')) + '\n')
    checker_tests = reject_output_mutations(output)
    print('Noise: proving independent keys and explicit public-context authentication', flush=True)
    contexts, context_output = proof(HERE / 'NK-contexts.cv', 'nk-contexts')
    contexts['queries'] = require_complete(context_output, CONTEXT_TARGETS)
    context_bounds_path = OUT / 'context-computational-bounds.txt'
    context_bounds_path.write_text('\n'.join(x for x in context_output.splitlines() if x.startswith('RESULT ')) + '\n')
    context_checker_tests = reject_output_mutations(context_output, CONTEXT_TARGETS)

    print('Noise: checking confidentiality mutations', flush=True)
    model_text = (HERE / 'NK-zdr.cv').read_text()
    mutants = {
        'leak-bit': ('out(c_publickeys, (S_r_pub, key_hash));', 'out(c_publickeys, (S_r_pub, key_hash, secret_bit));'),
        'leak-request-plaintext': ('out(c_N_init_send, (counter, ciphertext_data_send))',
                                  'out(c_N_init_send, (counter, ciphertext_data_send, plaintext_data_send))'),
    }
    mutation_records = {}
    for name, (old, new) in mutants.items():
        if model_text.count(old) != 1:
            raise ValueError(f'Mutation anchor changed: {name}')
        model = OUT / f'{name}.cv'
        model.write_text(model_text.replace(old, new))
        record, altered_output = proof(model, name)
        # An execution/parser error is not a semantic mutation rejection. These
        # must complete the original strategy and still prove both auth queries.
        actual = proven_targets(altered_output)
        if set(actual) != {'initiator_receives', 'responder_receives'}:
            raise ValueError(f'Mutant did not leave exactly secrecy unproved: {name}')
        if altered_output.splitlines().count('RESULT Could not prove bit secrecy of secret_bit.') != 1:
            raise ValueError(f'Mutant missing completed unproved secrecy result: {name}')
        if 'All queries proved.' in altered_output or '\nError:' in altered_output:
            raise ValueError(f'Invalid mutation result: {name}')
        try:
            require_complete(altered_output)
        except ValueError:
            pass
        else:
            raise ValueError(f'Complete-query checker accepted mutant: {name}')
        record['result'] = 'bit_secrecy_unproved_authentication_proved'
        record['model_sha256'] = digest(model)
        mutation_records[name] = record
    context_text = (HERE / 'NK-contexts.cv').read_text()
    context_mutants = {
        'context-leak-bit': ('out(c_public_hash,key_hash);', 'out(c_public_hash,(key_hash,secret_bit));'),
        'context-leak-request': ('out(c_N_init_send, (counter, ciphertext_data_send))',
                                'out(c_N_init_send, (counter, ciphertext_data_send, plaintext_data_send))'),
    }
    context_mutation_records = {}
    for name, (old,new) in context_mutants.items():
        if context_text.count(old) != 1:
            raise ValueError(f'Context mutation anchor changed: {name}')
        model = OUT / f'{name}.cv'
        model.write_text(context_text.replace(old,new))
        record, altered_output = proof(model, name)
        if set(proven_targets(altered_output, CONTEXT_TARGETS)) != {'initiator_receives','responder_receives'}:
            raise ValueError(f'Context mutant did not leave exactly secrecy unproved: {name}')
        if altered_output.splitlines().count('RESULT Could not prove bit secrecy of secret_bit.') != 1:
            raise ValueError(f'Context mutant did not complete the secrecy query: {name}')
        if 'All queries proved.' in altered_output or '\nError:' in altered_output:
            raise ValueError(f'Invalid context mutation result: {name}')
        record['result'] = 'bit_secrecy_unproved_context_authentication_proved'
        record['model_sha256'] = digest(model)
        context_mutation_records[name] = record
    print('Noise: testing byte-level production-wrapper/reference correspondence', flush=True)
    env = dict(os.environ, CARGO_HOME=str(ROOT / '.tools/cargo'), RUSTUP_HOME=str(ROOT / '.tools/rustup'),
               RUSTUP_TOOLCHAIN='1.100.0', CARGO_TARGET_DIR=str(OUT / 'runtime'))
    env['PATH'] = str(ROOT / '.tools/cargo/bin') + os.pathsep + env.get('PATH', '')
    cargo = ROOT / '.tools/cargo/bin/cargo'
    runtime = run([cargo, 'test', '--manifest-path', HERE / 'runtime/Cargo.toml',
                   '--locked', '--offline', '--lib', '--', '--nocapture'], OUT / 'runtime.log', env=env)
    runtime_output = (OUT / 'runtime.log').read_text()
    if 'test result: ok. 3 passed; 0 failed; 0 ignored; 0 measured; 0 filtered out;' not in runtime_output:
        raise ValueError('Expected all three production-profile runtime tests to execute')
    after = fingerprint()
    if after != before:
        raise ValueError('Source/tool inputs changed during the check; rerun')
    receipt = {
        'schema': 1, 'status': 'pass', 'scope': 'single-context-corruption-model-and-independent-key-public-context-NK-model',
        'implementation_refinement': 'checked byte schedule, framing, HMAC/HKDF construction and state transitions; native primitive implementations and computational typed-byte instantiation remain unproved',
        'verifier_version': version, 'source_sha256': before,
        'upstream_baseline': baseline, 'adapted_model': adapted, 'multi_context_model': contexts,
        'context_computational_bounds': {'path': str(context_bounds_path.relative_to(ROOT)), 'sha256': digest(context_bounds_path)},
        'context_semantic_mutations': context_mutation_records, 'context_checker_negative_tests': context_checker_tests,
        'computational_bounds': {'path': str(bounds_path.relative_to(ROOT)), 'sha256': digest(bounds_path)},
        'semantic_mutations': mutation_records, 'checker_negative_tests': checker_tests,
        'runtime_differential': runtime,
        'rustc_version': subprocess.check_output(['rustc', '-vV'], env=env, text=True),
        'seconds': round(time.monotonic()-start, 3),
    }
    receipt_path.write_text(json.dumps(receipt, indent=2, sort_keys=True) + '\n')
    print(f'Noise: 6 adapted computational queries proved; 4 semantic mutants rejected; '
          f'256 runtime profile cases passed ({receipt["seconds"]}s). Receipt: {receipt_path.relative_to(ROOT)}')


if __name__ == '__main__':
    try:
        main()
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f'Noise assurance check failed: {error}', file=sys.stderr)
        raise SystemExit(1)
