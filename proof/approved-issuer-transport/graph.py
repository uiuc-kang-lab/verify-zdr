"""Build the registered scheduler imports with the issuer's live transport types."""
import argparse
import json
from pathlib import Path
import sys
import tempfile

from stage import HERE, stage
import runpy
local = runpy.run_path(str(HERE / 'check.py'))
GRAPH, GRAPH_SHA, sha = (local[k] for k in ('GRAPH', 'GRAPH_SHA', 'sha'))
sys.path.remove(str(HERE))

sys.path.insert(0, str(HERE.parent / 'response-token-budget'))
import provider_graph as provider


def attach(root):
    original = root.read_text()
    with tempfile.TemporaryDirectory() as scratch:
        staged = Path(scratch)
        stage(root.parent, staged)
        for name in ('client', 'handshake', 'noise_nk', 'exchange', 'issued', 'source_transport_handoff'):
            root.with_name(name + '.rs').write_bytes((staged / (name + '.rs')).read_bytes())
    root.write_text(original + '\npub mod exchange;\npub mod issued;\npub mod source_transport_handoff;\n')


def prepare(work, qualified):
    if sha(GRAPH) != GRAPH_SHA:
        raise ValueError('different provider graph')
    receipt = json.loads(GRAPH.read_bytes())
    parent = provider.parent
    _, _, lower = parent.authenticated_inputs()
    registered = provider.grant.registered
    receiver = registered.authenticate(registered.RECEIVER, registered.RECEIVER_SHA)
    apps = work / 'applications'
    nodes, counts, _ = provider.grant.continuity.stage(apps, lower, receiver)
    provider.grant.strengthen(nodes[parent.handoff.OWNED][0])
    provider.strengthen(nodes)
    trees = parent.handoff.identity.tree_manifest
    manifest = parent.stopped.previous.manifest
    supplied = qualified / 'applications/exports'
    if (trees(nodes, receipt['application_verified']) != receipt['application_trees_sha256'] or
            manifest(supplied, nodes) != receipt['application_exports_sha256']):
        raise ValueError('different registered application inputs')
    verus = parent.handoff.route.qualified_tools(lower)
    root = nodes['confined_boundary'][0]
    attach(root)
    # The consumer also imports the raw port and relay. Rebuild every dependency
    # of approved_first whose Rust type identity changes with confined_boundary.
    needed = {'approved_first'}
    for name, (_, deps) in reversed(nodes.items()):
        if name in needed:
            needed.update(deps)
    closure = {name: entry for name, entry in nodes.items() if name in needed}
    affected = []
    for name, (_, deps) in closure.items():
        if name == 'confined_boundary' or any(d in affected for d in deps):
            affected.append(name)
    counts['confined_boundary'] += 14
    pins = {f: sha(supplied / f) for n in closure for f in (n + '.vir','lib' + n + '.rlib')}
    parent.handoff.identity.verify(apps, closure, counts, affected, verus, supplied, pins)
    return {'parent_graph_sha256': GRAPH_SHA, 'transport_receipt_sha256': sha(HERE / 'evidence.json'),
            'source_trees_sha256': trees(closure, affected), 'exports_sha256': manifest(apps / 'exports', closure),
            'verified': {n: counts[n] for n in affected}, 'graph_script_sha256': sha(Path(__file__))}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--work', type=Path, required=True)
    parser.add_argument('--provider-work', type=Path, required=True)
    args = parser.parse_args()
    args.work.mkdir()
    print(json.dumps(prepare(args.work.resolve(), args.provider_work.resolve()), sort_keys=True, indent=2))
