"""Check the reified original issued-responder equations against a strict predecessor export set."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import reify


HERE = Path(__file__).resolve().parent
LINK_NAME = 'anonymous-responder-link-evidence.json'
LINK_PIN = '1aaa346405e0dda80dc810f999cd7519dbe7b27421b795f42e0247297bd695a0'
EXPORT_PIN = 'dc82fa112d79f33a52cc33000dde61673d014f20710485f8cf63c3bfb6ef7d38'
IMPORTS = (
    'confined_boundary', 'query_driver', 'wire_origin', 'issued_inputs', 'application_frame',
    'issued_outputs', 'external_continuation', 'responder_origin', 'tokenizer_std_specs', 'confined_inference',
    'confined_producer', 'public_external', 'run_custody', 'approved_first', 'client_stream_io',
    'client_stream', 'owned_application', 'anonymous_responder_link',
)
RECEIPTS = {
    'issued-game-evidence.json': 'bf761c1107fa20f700300c7ed8c758322f34502c604937d9d189196a507e9f47',
    'issued-membership-evidence.json': 'dd2939711d395d9d10eb59d5a3f811cb4feb9c5f36f04ac55e31137dad1ebceb',
    'external-responder-evidence.json': 'bb0971c8a6fc376b1df4de62624e39f71d0b46de9cafe7adbd1b2c0c5e55941d',
}
LOCALS = ('reify.py', 'expressions.rs.in', 'correspondence.rs.in', 'selected_run.rs.in', 'stage_issued_terms.py', Path(__file__).name)
SEMANTIC = (
    ('reverse_external_keys', 'Leak(T_r_recv, T_r_send)', 'Leak(T_r_send, T_r_recv)', 'calculation'),
    ('change_static_dh_peer', 'DH(E_i_pub_rcvd, S_r_priv)', 'DH(S_r_pub, S_r_priv)', 'calculation'),
    ('reverse_external_wire', 'Leak(T_r_recv, T_r_send), packet_frame(packet_join(G_to_bitstring(E_r_pub_sent), payload2_enc))',
        'Leak(T_r_recv, T_r_send), packet_frame(packet_join(payload2_enc, G_to_bitstring(E_r_pub_sent)))', 'calculation'),
    ('replace_challenge', 'let prologue = v2_binding(challenge,S_r_pub)',
        'let prologue = v2_binding(G_to_bitstring(S_r_pub),S_r_pub)', 'replied_row'),
)
STRUCTURAL = (
    ('wrong_one_use_lane', 'get v2_peer_used(=(context,is_responder))', 'get v2_peer_used(=(context,is_initiator))'),
    ('wrong_membership_point', 'pow8(E_i_pub_rcvd) = pow8(E_i_pub_sent[j,context])',
        'pow8(E_i_pub_rcvd) = pow8(E_i_pub_rcvd)'),
)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def article(terms):
    template = (HERE / 'correspondence.rs.in').read_text()
    if template.count('/*generated*/') != 1:
        raise ValueError('missing unique article insertion')
    return template.replace('/*generated*/', terms) + (HERE / 'selected_run.rs.in').read_text()


def change(game, old, new):
    if game.count(old) != 1:
        raise ValueError('control must change one site: ' + old)
    return game.replace(old, new)


def load_game(root):
    proof = root / 'proof' / 'shared-responder-v2'
    for name, expected in {**RECEIPTS, LINK_NAME: LINK_PIN}.items():
        if digest((proof / name).read_bytes()) != expected:
            raise ValueError('predecessor receipt changed: ' + name)
    for receipt in ('issued-game-evidence.json', LINK_NAME):
        inputs = json.loads((proof / receipt).read_bytes())['source_sha256']
        for relative, expected in inputs.items():
            if digest((root / relative).read_bytes()) != expected:
                raise ValueError('different authenticated input ' + relative)
    sys.path.insert(0, str(proof))
    import issued_game
    if Path(issued_game.__file__).resolve() != (proof / 'issued_game.py').resolve():
        raise ValueError('wrong issued game generator')
    game = issued_game.generate()
    if digest(game.encode()) != reify.GAME:
        raise ValueError('unexpected original issued game')
    receipts = {name: json.loads((proof / name).read_bytes()) for name in RECEIPTS}
    if receipts['issued-game-evidence.json']['game_sha256'] != reify.GAME:
        raise ValueError('issued game is not the authenticated input')
    for name in ('issued-membership-evidence.json', 'external-responder-evidence.json'):
        if receipts[name]['issued_game_sha256'] != reify.GAME:
            raise ValueError('issuer binding mismatch in ' + name)
    if receipts['issued-membership-evidence.json']['erased_game_sha256'] != reify.GAME:
        raise ValueError('monitored membership game erasure mismatch')
    return game


def verify(verus, exports, work, source, name, function=None):
    case = work / name
    case.mkdir(exist_ok=False)
    path = case / 'issued_terms.rs'
    path.write_text(source)
    flags = [str(verus), '--no-cheating', '--triggers-mode', 'silent', '--rlimit', '45',
             '--crate-type', 'lib', '--crate-name', 'issued_terms', '-L', f'dependency={exports}']
    for dep in IMPORTS:
        flags.extend(['--extern', f'{dep}={exports}/lib{dep}.rlib', '--import', f'{dep}={exports}/{dep}.vir'])
    proc = subprocess.run([*flags, str(path)], cwd=case, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                          text=True, timeout=240)
    (case / 'verus.log').write_text(proc.stdout)
    if not function:
        if proc.returncode or 'verification results:: 5 verified, 0 errors' not in proc.stdout:
            raise RuntimeError(f'positive qualification failed at {case}:\n{proc.stdout}')
        return {'verified': 5, 'errors': 0}
    errors = re.findall(r'^error: (.+)$', proc.stdout, re.M)
    accepted = {'postcondition not satisfied', 'assertion failed', 'precondition not satisfied'}
    if proc.returncode == 0 or not any(err in accepted for err in errors):
        raise RuntimeError(f'missing semantic rejection for {name}:\n{proc.stdout}')
    if any(err not in accepted and not err.startswith('aborting due to') for err in errors):
        raise RuntimeError(f'unexpected rejection for {name}:\n{proc.stdout}')
    lines = source.splitlines()
    start = next(i + 1 for i, line in enumerate(lines) if line.startswith('pub proof fn ' + function + '<'))
    end = next(i + 1 for i, line in enumerate(lines) if i + 1 > start and line == '}')
    marked = [int(line) for line in re.findall(r'issued_terms[.]rs:(\d+):', proc.stdout)]
    if not any(start <= line <= end for line in marked):
        raise RuntimeError(f'wrong failed proof in {name}:\n{proc.stdout}')
    return {'function': function, 'diagnostic': next(err for err in errors if err in accepted)}


def authenticated_exports(root, work, verus, supplied):
    # load_game ran first: its authenticated source-root module path is active.
    import check_anonymous_responder_link as predecessor

    proof = root / 'proof' / 'shared-responder-v2'
    archived = json.loads((proof / LINK_NAME).read_bytes())
    if Path(predecessor.__file__).resolve() != (proof / 'check_anonymous_responder_link.py').resolve():
        raise ValueError('wrong anonymous responder qualifier')
    stage = work / 'predecessor'
    stage.mkdir()
    prior, entries = predecessor.stage(stage)
    if (
        set(entries) != set(IMPORTS)
        or {name: list(deps) for name, (_, deps) in entries.items()} != archived['dependency_closure']
        or predecessor.digests(stage, entries) != archived['verified_trees_sha256']
        or predecessor.expected(prior) != archived['verified']
    ):
        raise ValueError('different staged J proof or dependency graph')
    manifest = HERE / 'qualified-exports.json'
    if digest(manifest.read_bytes()) != EXPORT_PIN:
        raise ValueError('different archived metadata manifest')
    expected = json.loads(manifest.read_bytes())
    files = {f for dep in IMPORTS for f in (dep + '.vir', 'lib' + dep + '.rlib')}
    if set(expected) != files:
        raise ValueError('incomplete archived metadata manifest')
    if supplied is None:
        counts = predecessor.previous.returned.verify(stage, entries, verus, archived['verified'])
        if counts != archived['verified']:
            raise ValueError('incomplete fresh qualification')
        exports = stage / 'exports'
    else:
        exports = work / 'authenticated-exports'
        exports.mkdir()
        # Supply the verifier only with private copies of the exact authenticated closure.
        # A modified path, an unrelated additional crate or a replacement after this
        # check cannot add metadata to the verifier's dependency directory.
        for name in sorted(files):
            target = exports / name
            shutil.copyfile(supplied / name, target)
            if digest(target.read_bytes()) != expected[name]:
                raise ValueError('unqualified cached dependency: ' + name)
    if predecessor.digests(stage, entries) != archived['verified_trees_sha256']:
        raise ValueError('staged J graph changed during qualification')
    actual = {name: digest((exports / name).read_bytes()) for name in sorted(files)}
    # Path-dependent compiler metadata belongs to this particular invocation.
    (work / 'imported-exports.json').write_text(json.dumps(actual, indent=2, sort_keys=True)+'\n')
    return exports, archived


def replay(root, supplied_exports, work, verus):
    game = load_game(root)
    source_root = root / 'proof' / 'shared-responder-v2'
    predecessor = json.loads((source_root / 'external-responder-evidence.json').read_bytes())
    bundle = {name: digest((verus.parent / name).read_bytes()) for name in predecessor['tools_sha256']}
    rustc = Path(subprocess.check_output(['rustup', 'which', 'rustc'], text=True).strip())
    rustc_hash = digest(rustc.read_bytes())
    if bundle != predecessor['tools_sha256'] or rustc_hash != predecessor['rustc_sha256']:
        raise ValueError('different verifier, solver, standard library or Rust compiler')
    exports, linked = authenticated_exports(root, work, verus, supplied_exports)
    terms = reify.generate(game)
    source = article(terms)
    result = verify(verus, exports, work, source, 'positive')
    controls = {}
    for name, old, new, function in SEMANTIC:
        # Only deliberate negative cases bypass the genuine-game digest.
        mutant = change(game, old, new)
        mutant_article = article(reify.generated(mutant))
        if mutant_article == source:
            raise ValueError('changed original game failed to change the article: ' + name)
        controls[name] = verify(verus, exports, work, mutant_article, name, function)
    for name, old, new in STRUCTURAL:
        try:
            reify.generated(change(game, old, new))
        except ValueError as error:
            if not str(error).startswith('unexpected token in let responder('):
                raise
            controls[name] = {'diagnostic': 'rejected responder process shape'}
        else:
            raise ValueError('structural control accepted: ' + name)
    return {
        'schema': 'original-issued-responder-terms-v1',
        'game_sha256': reify.GAME,
        'receipts_sha256': {**RECEIPTS, LINK_NAME: LINK_PIN},
        'predecessor_verified': linked['verified'],
        'predecessor_trees_sha256': linked['verified_trees_sha256'],
        'predecessor_dependency_closure': linked['dependency_closure'],
        'qualified_export_manifest_sha256': EXPORT_PIN,
        'qualifier_sha256': {k: digest((HERE / k).read_bytes()) for k in LOCALS},
        'source_sha256': {k: digest((source_root / k).read_bytes()) for k in
                          ('issued_game.py', 'issued_epoch.rs.in', 'responder_origin.rs', 'stage_responder_origin.py',
                           'anonymous_responder_link.rs', 'stage_anonymous_responder_link.py')},
        'proof_sha256': digest(source.encode()),
        'lowered_terms_sha256': digest(terms.encode()),
        'verification': result,
        'controls': controls,
        'tools_sha256': bundle,
        'rustc_sha256': rustc_hash,
    }


def main():
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--source-root', type=Path, default=Path.cwd())
    cli.add_argument('--exports', type=Path, help='use the exact independently qualified J exports in the pinned manifest')
    cli.add_argument('--work', type=Path, help='new directory to preserve sources and verifier logs')
    cli.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    args = cli.parse_args()
    if not args.verus:
        cli.error('source scripts/env.sh or provide --verus')
    with tempfile.TemporaryDirectory() as tmp:
        work = args.work.resolve() if args.work else Path(tmp)
        if args.work:
            work.mkdir(parents=True, exist_ok=False)
        result = replay(args.source_root.resolve(), args.exports.resolve() if args.exports else None, work, args.verus.resolve())
        print(json.dumps(result, sort_keys=True, indent=2))


if __name__ == '__main__':
    main()
