"""Exercise the original registered finish both before and after the matching V2 response returns."""
import argparse
import json
from pathlib import Path
import tempfile

import check_authenticated_route_sessions as base
import check_registered_receipt_identity as verified

HERE = Path(__file__).resolve().parent
PREVIOUS = HERE / 'authenticated-route-sessions.json'
PREVIOUS_SHA = '7e470775158646f0b32756f25888dc25a22b4cf80c68f6f20f5a173c9311c583'
PROOF = HERE / 'registered-receipt-identity-evidence.json'
PROOF_SHA = '8bfefaa08b46a9043d3e88982c17e6de2585e7884ea043490c1af9e91c70582a'
sha = base.matched.sha
once = base.matched.fixture.once


def build(work):
    if sha(PREVIOUS) != PREVIOUS_SHA:
        raise ValueError('different two-client fixture')
    cargo, original = base.build(work)
    main, old_service = cargo / 'main.rs', cargo / 'legacy.rs'
    witness = json.loads(PREVIOUS.read_bytes())
    if any(sha(p) != witness['source_sha256'][p.name] for p in (main, old_service)):
        raise ValueError('different prerequisite fixture sources')
    source = work / 'registered'
    source.mkdir()
    _, nodes, counts, changed, _, sources = verified.stage(source, 'complete')
    for name, (library, deps) in nodes.items():
        manifest = cargo / name / 'Cargo.toml'
        if not manifest.is_file() or name == 'tokenizer_std_specs':
            continue
        old, old_deps = original[name]
        if old_deps != deps:
            raise ValueError('different ordinary dependency list for ' + name)
        before, after = json.dumps(str(old)), json.dumps(str(library))
        manifest.write_text(once(manifest.read_text(), 'path=' + before, 'path=' + after))
    # The old service leaves the received response ready on its actual socket.
    # Its registered owner now finishes it under either completion order.
    old_service.write_text(once(old_service.read_text(), '    mixed_receipt::receipt_origin::finish(ledger, slot);\n', ''))
    code = main.read_text()
    first = '            let request = wire(&mut app, socket, Output::Request, Some(true));'
    second = '            let mut wire_host = ReadyHost::default();'
    code = once(code, first, '            if slot == 0 { owner.record_installation(&mut ledger); }\n' + first)
    code = once(code, second, '            if slot == 1 { owner.record_installation(&mut ledger); }\n' + second)
    main.write_text(code)
    return cargo, nodes, counts, changed, sources


def replay(work, weights):
    if sha(PROOF) != PROOF_SHA:
        raise ValueError('different registered receipt proof')
    cargo, nodes, counts, changed, sources = build(work)
    proof = json.loads(PROOF.read_bytes())
    trees = {name: verified.prior.source_tree(nodes[name][0].parent) for name in changed}
    expected = {
        'phase': 'complete',
        'predecessor_sha256': verified.PIN,
        'verified': counts,
        'new_trees_sha256': trees,
        'qualified_affected': {name: counts[name] for name in changed},
        'source_sha256': {verified.prior.input_key(p): sha(p) for p in sources},
        'dependency_closure': verified.prior.previous.joint.inputs(nodes),
    }
    if any(proof[key] != value for key, value in expected.items()):
        raise ValueError('different registered receipt proof inputs')
    packages = base.execute(cargo, weights)
    if packages != json.loads(PREVIOUS.read_bytes())['registry_packages']:
        raise ValueError('different offline registry dependency count')
    return {'result': base.EXPECTED, 'registry_packages': packages, 'native_predecessor_sha256': PREVIOUS_SHA,
            'original_finish_order': ['before matching V2 response', 'after matching V2 response'],
            'proof_receipt_sha256': sha(PROOF), 'verified_sources_sha256': trees,
            'source_sha256': {p.name: sha(p) for p in (Path(__file__), cargo / 'main.rs', cargo / 'legacy.rs')}}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--weights', type=Path, default=base.matched.ROOT / '.tools/qwen3/weights.bf16')
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        result = replay(Path(tmp), args.weights.resolve())
    print(json.dumps(result, sort_keys=True, indent=2))
