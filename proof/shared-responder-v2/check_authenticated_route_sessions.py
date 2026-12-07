"""Run two accepted clients through the same authenticated receipt dispatcher with reversed slot allocation."""
import argparse
import json
from pathlib import Path
import subprocess
import tempfile

import check_matched_receipts as matched
import check_authenticated_receipt_route as verified

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE / 'matched-receipts-evidence.json'
PREVIOUS_SHA = 'ecc0cd6fa4f00be688e69f9b0db1eafa8f2c41cc47da6d7b58a1f1174e59d9d8'
PROOF_SHA = '2e9d0ee065d741659e7df76dbe9124f386a21846a7eeab5417dbe8860d3a777e'
CASES = HERE / 'authenticated_route_sessions.rs.in'
EXPECTED = 'Both authenticated client sockets delivered their own distinct response and receipt through reversed registrar slots'


def build(work):
    if matched.sha(PREVIOUS) != PREVIOUS_SHA:
        raise ValueError('different prerequisite native fixture')
    cargo, nodes = matched.build(work)
    main = cargo / 'main.rs'
    legacy = cargo / 'legacy.rs'
    pins = json.loads(PREVIOUS.read_bytes())['source_sha256']
    if any(matched.sha(p) != pins[p.name] for p in (main, legacy)):
        raise ValueError('different ordinary fixture before linking authenticated routes')
    verified.route.attach(work / 'source', nodes)
    crate = verified.CRATE
    library = nodes[crate][0]
    # This child adds the mixed writer to its predecessor's dependency list.
    parent = verified.previous.CRATE
    if nodes[crate][1] != (*nodes[parent][1], parent):
        raise ValueError('different authenticated dispatcher imports')
    manifest = (cargo / parent / 'Cargo.toml').read_text()
    manifest = matched.fixture.once(manifest, f'name="{parent}"', f'name="{crate}"')
    manifest = matched.fixture.once(manifest, json.dumps(str(nodes[parent][0])), json.dumps(str(library)))
    directory = cargo / crate
    directory.mkdir()
    (directory / 'Cargo.toml').write_text(manifest + f'{parent}={{path="../{parent}"}}\n')
    with (cargo / 'Cargo.toml').open('a') as project:
        project.write(f'{crate}={{path="{crate}"}}\n')

    initial = main.read_text()
    before = initial.index('impl Handler for SameAnswer {')
    entry = initial.index('fn main() {', before)
    main.write_text(initial[:before] + CASES.read_text() + '\n' +
                    matched.fixture.once(initial[entry:], matched.EXPECTED, EXPECTED))
    old = legacy.read_text()
    begin = old.index('        assert_eq!(body,', old.index('impl Handler for Answer {'))
    end = old.index('\n    }', begin)
    legacy.write_text(old[:begin] + '''        let answer = super::fixture_answer(body);
        dest[..answer.len()].copy_from_slice(answer);
        Completion::Complete(answer.len())''' + old[end:])
    return cargo, nodes


def execute(cargo, weights):
    subprocess.run(['cargo', 'metadata', '--offline', '--format-version=1'], cwd=cargo,
                   check=True, stdout=subprocess.DEVNULL)
    registry = matched.selected.registry(cargo / 'Cargo.lock')
    if not registry or not registry <= matched.selected.registry(matched.ROOT / 'tee/Cargo.lock'):
        raise ValueError('fixture uses different registry inputs')
    proc = subprocess.check_output(['cargo', 'build', '--release', '--offline', '--locked', '--quiet',
                                    '--message-format=json-render-diagnostics'], cwd=cargo, text=True)
    binaries = [m['executable'] for m in map(json.loads, proc.splitlines()) if m.get('reason') == 'compiler-artifact'
                and m['target']['name'] == 'late-recipient' and m.get('executable')]
    if len(binaries) != 1:
        raise ValueError('missing authenticated receipt fixture executable')
    result = subprocess.check_output([binaries[0], weights], cwd=cargo, text=True, timeout=120).splitlines()
    if result != [EXPECTED]:
        raise ValueError('different authenticated receipt result')
    return len(registry)


def replay(work, weights):
    cargo, nodes = build(work)
    qualification = HERE / 'authenticated-receipt-route-evidence.json'
    if matched.sha(qualification) != PROOF_SHA:
        raise ValueError('different authenticated receipt qualification')
    record = json.loads(qualification.read_bytes())
    if record['predecessor_sha256'] != verified.PIN or record['dependency_closure'] != verified.previous.joint.inputs(nodes):
        raise ValueError('different authenticated route graph')
    trees = {n: verified.source_tree(nodes[n][0].parent) for n in record['new_trees_sha256']}
    if (trees != record['new_trees_sha256'] or verified.CRATE not in trees
            or any(matched.sha(verified.previous.previous.ROOT / p) != h for p, h in record['source_sha256'].items())):
        raise ValueError('ordinary fixture sources differ from the verified route')
    packages = execute(cargo, weights)
    sources = (Path(__file__), CASES, cargo / 'main.rs', cargo / 'legacy.rs')
    return {'result': EXPECTED, 'registry_packages': packages, 'proof_receipt_sha256': matched.sha(qualification),
            'native_predecessor_sha256': PREVIOUS_SHA, 'source_sha256': {p.name: matched.sha(p) for p in sources},
            'verified_sources_sha256': trees}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--weights', type=Path, default=matched.ROOT / '.tools/qwen3/weights.bf16')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        result = replay(Path(tmp), args.weights.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
