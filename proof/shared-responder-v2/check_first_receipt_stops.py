"""Stop with an original receipt ready on one run and a V2 receipt ready on another."""
import argparse
import json
from pathlib import Path
import tempfile

import check_receipt_law_sessions as matched
import check_registered_receipt_history as verified

HERE = Path(__file__).resolve().parent
PRIOR = HERE / 'receipt-law-sessions.json'
PRIOR_SHA = '1005ee64bc0824b6a6d60c3c8b51d0412dca119a95cf606871e083474fd68058'
PROOF = HERE / 'registered-receipt-history-evidence.json'
PROOF_SHA = '62ec3038ff6d55476109a01fcd512e0fa80739c40f5b26aed1b9be4cf683146a'
STOP = HERE / 'first_receipt_stop.rs.in'
sha = matched.sha
once = matched.once


def add_stops(main):
    source = main.read_text()
    source = once(source, 'fn exercise(d: &Deployment, model:', '''#[derive(Clone,Copy,PartialEq,Eq)]
enum First { Original, V2 }

fn exercise(d: &Deployment, model:''')
    source = once(source, 'stop: Option<usize>) {', 'stop: Option<usize>, early: Option<First>) {')
    after_original = '            let request = wire(&mut app, socket, Output::Request, Some(true));'
    before_original = '            if slot == 1 { checked_port('
    for anchor, slot, role in [(after_original, 0, 'Original'), (before_original, 1, 'V2')]:
        source = once(source, anchor, f'            if slot=={slot} && early==Some(First::{role}) {{\n'
                      + STOP.read_text() + '            }\n' + anchor)
    source = once(source, 'assert!(stop.is_none());', 'assert!(stop.is_none() && early.is_none());')
    source = once(source, 'exercise(&d, &model, Some(prefix));', 'exercise(&d, &model, Some(prefix), None);')
    source = once(source, 'exercise(&d, &model, None);', '''exercise(&d, &model, None, Some(First::Original));
    exercise(&d, &model, None, Some(First::V2));
    exercise(&d, &model, None, None);''')
    main.write_text(source)


def fixture(work, nodes):
    if sha(PRIOR) != PRIOR_SHA:
        raise ValueError('different baseline native fixture')
    cargo, prior_nodes, *_ = matched.previous.build(work)
    for name, (src, deps) in nodes.items():
        manifest = cargo / name / 'Cargo.toml'
        if not manifest.is_file() or name == 'tokenizer_std_specs':
            continue
        old, old_deps = prior_nodes[name]
        if deps != old_deps:
            raise ValueError('changed ordinary dependency list for ' + name)
        manifest.write_text(once(manifest.read_text(), 'path=' + json.dumps(str(old)), 'path=' + json.dumps(str(src))))
    matched.exercise(cargo)
    pins = json.loads(PRIOR.read_bytes())['source_sha256']
    inputs = (cargo/'main.rs', cargo/'legacy.rs', cargo/'old_traffic.rs', Path(matched.__file__), matched.SUPPORT)
    if any(sha(path) != pins[path.name] for path in inputs):
        raise ValueError('baseline native executable sources differ')
    add_stops(cargo/'main.rs')
    return cargo


def replay(work, weights):
    if sha(PROOF) != PROOF_SHA:
        raise ValueError('different registered receive history proof')
    source = work/'scheduled'
    source.mkdir()
    record = json.loads(PROOF.read_bytes())
    _, nodes, counts, changed, _, files = verified.stage(source)
    trees = verified.identity.tree_manifest(nodes, changed)
    if (record['verified'] != counts or record['new_trees_sha256'] != trees
            or record['source_sha256'] != verified.source_hashes(files)
            or record['dependency_closure'] != verified.route.previous.joint.inputs(nodes)):
        raise ValueError('different verified receipt history graph')
    cargo = fixture(work, nodes)
    count = matched.previous.base.execute(cargo, weights)
    if count != json.loads(PRIOR.read_bytes())['registry_packages']:
        raise ValueError('different native dependencies')
    return {'native_predecessor_sha256': PRIOR_SHA, 'proof_sha256': sha(PROOF),
            'independent_stops': ['original ready before V2', 'V2 ready before original'],
            'only_ready_writer_transferred_bytes': [0,0], 'private_deliveries_at_each_probe': 0,
            'stopped_prefixes_before_flush': list(matched.STOPS), 'completed_two_clients': True,
            'registry_packages': count, 'verified_source_trees': trees,
            'source_sha256': {p.name: sha(p) for p in (Path(__file__), STOP, cargo/'main.rs')}}


if __name__ == '__main__':
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--weights', type=Path, default=matched.previous.base.matched.ROOT / '.tools/qwen3/weights.bf16')
    args = cli.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        data = replay(Path(tmp), args.weights.resolve())
    print(json.dumps(data, sort_keys=True, indent=2))
