"""Replay a successful local request through both qualified receipt writers and both private recipients."""
import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path.insert(0, str(HERE / 'delayed-prompt'))
import check_late_vector as fixture
import check_mixed_receipt as verifier
import check_prompt_port as selected

EXPECTED = 'Both clients completed after the two addressed 36-byte receipts matched and both services accepted them'
PROOF_RECEIPT_SHA256 = 'ccfe4ff58d1ee83e86fd4009a0ed24a6f180ec037d8a626d98a69f9bbe4df4bb'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def build(work):
    support = work / 'support'
    support.mkdir()
    cargo = fixture.stage_fixture(support, ROOT, HERE)
    source = work / 'source'
    source.mkdir()
    _, nodes = verifier.stage(source)
    needed = set()

    def package(name):
        if name in needed or name == 'tokenizer_std_specs':
            return
        needed.add(name)
        library, deps = nodes[name]
        for dep in deps:
            package(dep)
        directory = cargo / name
        directory.mkdir(exist_ok=True)
        manifest = (f'[package]\nname="{name}"\nversion="0.1.0"\nedition="2021"\n[lib]\n'
                    f'path={json.dumps(str(library))}\n[dependencies]\n'
                    f'vstd={{path={json.dumps(str(ROOT / ".tools/verus-source/source/vstd"))}}}\n')
        manifest += ''.join(f'{dep}={{path="../{dep}"}}\n' for dep in deps if dep != 'tokenizer_std_specs')
        if name == 'confined_boundary':
            manifest += '[features]\ndefault=["client-io"]\nclient-io=[]\n'
        if name == 'confined_inference':
            manifest += '[features]\ndefault=["decoder","tokenizer"]\ndecoder=[]\ntokenizer=[]\n'
        (directory / 'Cargo.toml').write_text(manifest)

    package(verifier.CRATE)
    archive = cargo / 'Cargo.toml'
    manifest = archive.read_text()
    for name in ('cli_input', 'independent_private', verifier.CRATE):
        manifest += f'{name}={{path="{name}"}}\n'
    archive.write_text(manifest)
    main = cargo / 'main.rs'
    head, separator, _ = main.read_text().partition('struct Body(')
    if not separator:
        raise ValueError('missing ordinary socket startup')
    previous = (HERE / 'independent_orders.rs.in').read_text()
    helpers, separator, _ = previous.partition('fn exercise(first_old: bool')
    if not separator:
        raise ValueError('missing selected input helpers')
    stock = (HERE / 'owned_application_vectors.rs').read_text()
    start = stock.index('fn wire<')
    writer = stock[start:stock.index('\n}', start) + 2]
    writer = fixture.once(writer, "App<'_, '_, '_, H>", "App<'_, '_, '_, '_, H>")
    main.write_text(head + writer + '\n' + helpers + (HERE / 'matched_receipts.rs.in').read_text())
    service = cargo / 'legacy.rs'
    old = fixture.once(service.read_text(), 'assert_eq!(body,b"private input");',
                       r'assert_eq!(body,b"ZNR1\0\0\0\x02old");')
    service.write_text(old + (HERE / 'original_vector_service.rs.in').read_text() +
                       (HERE / 'matched_receipt_service.rs.in').read_text())
    return cargo, nodes


def replay(work, weights):
    cargo, nodes = build(work)
    receipt = HERE / 'mixed-receipt-evidence.json'
    if sha(receipt) != PROOF_RECEIPT_SHA256:
        raise ValueError('different formal verification receipt')
    checked = json.loads(receipt.read_bytes())
    tree = verifier.tools.sources.source_tree
    writers = {name: tree(nodes[name][0].parent) for name in verifier.affected(nodes)}
    if writers != checked['new_trees_sha256'] or verifier.joint.inputs(nodes) != checked['dependency_closure']:
        raise ValueError('receipt replay sources differ from verified sources')
    subprocess.run(['cargo', 'metadata', '--offline', '--format-version=1'], cwd=cargo, check=True, stdout=subprocess.DEVNULL)
    registry = selected.registry(cargo / 'Cargo.lock')
    if not registry or not registry <= selected.registry(ROOT / 'tee/Cargo.lock'):
        raise ValueError('different registry packages')
    data = subprocess.check_output(['cargo', 'build', '--release', '--locked', '--offline', '--quiet',
                                    '--message-format=json-render-diagnostics'], cwd=cargo, text=True)
    binaries = [msg['executable'] for msg in map(json.loads, data.splitlines()) if msg.get('reason') == 'compiler-artifact'
                and msg['target']['name'] == 'late-recipient' and msg.get('executable')]
    if len(binaries) != 1:
        raise ValueError('missing matched receipt executable')
    output = subprocess.check_output([binaries[0], weights], text=True, timeout=120).splitlines()
    if output != [EXPECTED]:
        raise ValueError('different matched receipt result')
    files = [Path(__file__), HERE / 'matched_receipts.rs.in', HERE / 'matched_receipt_service.rs.in',
             HERE / 'independent_orders.rs.in', HERE / 'original_vector_service.rs.in', cargo / 'main.rs', cargo / 'legacy.rs']
    return {'result': output[0], 'registry_packages': len(registry), 'source_sha256': {p.name: sha(p) for p in files},
            'proof_receipt_sha256': PROOF_RECEIPT_SHA256, 'writer_sha256': writers}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work', type=Path)
    parser.add_argument('--weights', type=Path, default=ROOT / '.tools/qwen3/weights.bf16')
    args = parser.parse_args()
    if args.work:
        args.work.mkdir()
        result = replay(args.work.resolve(), args.weights.resolve())
    else:
        with tempfile.TemporaryDirectory() as fresh:
            result = replay(Path(fresh), args.weights.resolve())
    print(json.dumps(result, indent=2, sort_keys=True))
