"""Run each receipt experiment to completion without a live counterpart and compare its returned transcript."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

import check_first_receipt_stops as previous
import check_independent_receipt as verified

HERE = Path(__file__).resolve().parent
PRIOR = HERE / 'first-receipt-stops.json'
PRIOR_SHA = '3c1bcf51b4a91944ffe21e3ac14365f7807c57a7231c1090b8e40bda3a11c140'
PROOF = HERE / 'independent-receipt-evidence.json'
PROOF_SHA = '35e9129604d4c4ad2a964a5d52313af592015afa6579c845de0f43c21ace2028'
EXERCISE = HERE / 'independent_schedule_sessions.rs.in'
EXPECTED = 'Independent receipt drivers matched two Snow sessions in both execution orders'
sha, once = previous.sha, previous.once


def fixture(work, nodes):
    if sha(PRIOR) != PRIOR_SHA:
        raise ValueError('different preceding local receipt test')
    cargo = previous.fixture(work, nodes)
    main, old = cargo / 'main.rs', cargo / 'legacy.rs'
    if sha(main) != json.loads(PRIOR.read_bytes())['source_sha256']['main.rs']:
        raise ValueError('different first-receipt fixture')
    code = main.read_text()
    begin = code.index('fn connect_existing<')
    end = code.index('\n}', begin) + 2
    local = code[begin:end]
    for before, after in (
        ('fn connect_existing<', 'fn connect_local<'),
        ('n:u8,expected:&(Vec<u8>,Vec<u8>))->usize', 'n:u8)->(Vec<u8>,Vec<u8>)'),
        (';assert_eq!(f,expected.0)', ''), (';assert_eq!(v,expected.1)', ''),
        ('ctx, f.try_into()', 'ctx, f.as_slice().try_into()'),
        ('\n    socket\n}', '\n    (f,v)\n}'),
    ):
        local = once(local, before, after)
    code = code[:end] + '\n' + local + code[end:]
    begin = code.index('fn exercise(d: &Deployment, model:')
    end = code.index('fn main() {', begin)
    code = code[:begin] + EXERCISE.read_text() + '\n' + code[end:]
    begin = code.index('    for prefix in ', code.index('fn main() {'))
    end = code.index('\n}', begin)
    main.write_text(code[:begin] + '    for original_first in [true, false] { exercise(&d, &model, original_first); }\n'
                    + '    println!(' + json.dumps(EXPECTED) + ');' + code[end:])
    legacy = old.read_text()
    begin = legacy.index('pub(super) fn bootstrap(')
    end = legacy.index('\n}', begin) + 2
    enrolled = legacy[begin:end]
    enrolled = once(enrolled, 'fn bootstrap(pool:', "fn enrolled<'b>(factory:application_scheduler::private_ports::Factory<'b>,pool:")
    enrolled = once(enrolled, '->Machine{', "->authenticated_receipt_route::original_recipient::Bootstrap<'b,SnowGame,Cofactor,Sha>{")
    enrolled = once(enrolled, 'let mut m=Scheduler::new(SnowGame::new(true).0,2,2);',
                    'let mut m=authenticated_receipt_route::original_recipient::Bootstrap::new(factory,Scheduler::new(SnowGame::new(true).0,2,2));')
    for method in ('next_write', 'next_read'):
        if enrolled.count('m.' + method + '(') != 2:
            raise ValueError('different bootstrap socket reads or writes')
        enrolled = enrolled.replace('m.' + method + '(', 'm.machine().' + method + '(')
    old.write_text(legacy[:end] + '\n' + enrolled + legacy[end:])
    return cargo


def execute(cargo, weights):
    matched = previous.matched.previous.base.matched
    subprocess.run(['cargo', 'metadata', '--offline', '--format-version=1'], cwd=cargo,
                   check=True, stdout=subprocess.DEVNULL)
    packages = matched.selected.registry(cargo / 'Cargo.lock')
    if not packages or not packages <= matched.selected.registry(matched.ROOT / 'tee/Cargo.lock'):
        raise ValueError('different registry packages for the independent drivers')
    output = subprocess.check_output(['cargo', 'build', '--release', '--offline', '--locked', '--quiet',
                                      '--message-format=json-render-diagnostics'], cwd=cargo, text=True)
    binaries = [m['executable'] for m in map(json.loads, output.splitlines())
                if m.get('reason') == 'compiler-artifact' and m['target']['name'] == 'late-recipient'
                and m.get('executable')]
    if len(binaries) != 1:
        raise ValueError('expected one receipt test binary')
    result = subprocess.check_output([binaries[0], weights], cwd=cargo, text=True, timeout=120)
    if result.splitlines() != [EXPECTED]:
        raise ValueError('different independently executed application result')
    return len(packages)


def replay(work, weights):
    if sha(PROOF) != PROOF_SHA:
        raise ValueError('different independent receipt driver proof')
    source = work / 'independent'
    source.mkdir()
    _, nodes, counts, changed, _, files = verified.stage(source)
    trees = verified.prior.identity.tree_manifest(nodes, changed)
    record = json.loads(PROOF.read_bytes())
    if (record['verified'] != counts or record['new_trees_sha256'] != trees
            or record['source_sha256'] != verified.prior.source_hashes(files)
            or record['dependency_closure'] != verified.prior.route.previous.joint.inputs(nodes)):
        raise ValueError('different independent receipt driver sources')
    cargo = fixture(work, nodes)
    count = execute(cargo, weights)
    if count != json.loads(PRIOR.read_bytes())['registry_packages']:
        raise ValueError('different package set size')
    return {'native_predecessor_sha256': PRIOR_SHA, 'proof_sha256': PROOF_SHA,
            'execution_orders': ['original completed before V2 constructed', 'V2 completed before original constructed'],
            'public_labels': [0, 1], 'original_registrar_rows': [1, 0], 'per_write_limit': 7,
            'completed_receipt_lengths': [36, 36], 'private_records_compared': 2,
            'registry_packages': count, 'verified_source_trees': trees,
            'source_sha256': {p.name: sha(p) for p in (Path(__file__), EXERCISE, cargo/'main.rs', cargo/'legacy.rs', cargo/'old_traffic.rs')}}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--weights', type=Path, default=previous.matched.previous.base.matched.ROOT / '.tools/qwen3/weights.bf16')
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        data = replay(Path(tmp), args.weights.resolve())
    print(json.dumps(data, sort_keys=True, indent=2))
