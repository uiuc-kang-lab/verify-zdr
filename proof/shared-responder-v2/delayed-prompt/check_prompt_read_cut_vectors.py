"""Replay the selected CLI input regressions with the checked per-read histories on both readers."""
import argparse
import hashlib
import json
from pathlib import Path
import sys
import tempfile


def digest(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def run(root, work):
    proof = root / 'proof/shared-responder-v2'
    sys.path[:0] = [str(proof), str(proof / 'delayed-prompt')]
    import check_prompt_read_cuts as cuts
    import cli_input_vectors as native

    receipt = proof / 'prompt-read-cuts-evidence.json'
    pin = '2347ab8e102ea3ce3bb676b25355c741723eba036f1609450012f990deec752e'
    if digest(receipt) != pin:
        raise ValueError('different prompt read proof receipt')
    expected = json.loads(receipt.read_bytes())
    previous, nodes = cuts.stage(work)
    if (expected['predecessor_sha256'] != cuts.PIN
            or expected['new_trees_sha256'] != cuts.source_trees(nodes)
            or expected['dependency_closure'] != cuts.previous.joint.inputs(nodes)
            or expected['verified'] != previous['verified'] | expected['rechecked']):
        raise ValueError('different verified prompt read sources')
    cli = nodes[cuts.CLI][0]
    module = cli.with_name(cuts.ARTICLE)
    caller = nodes[cuts.APPLICATION][0].with_name(cuts.previous.CALLER.name)
    ordinary = work / 'ordinary'
    ordinary.mkdir()
    replay = native.native(ordinary, root, nodes, cli)
    return {**replay, 'proof_receipt_sha256': pin, 'read_history_sha256': {
        f.name: digest(f) for f in (Path(__file__), cuts.TEMPLATE, module, caller)
    }}


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root', type=Path, default=Path.cwd())
    parser.add_argument('--work', type=Path)
    args = parser.parse_args()
    if args.work:
        args.work.mkdir()
        result = run(args.root.resolve(), args.work.resolve())
    else:
        with tempfile.TemporaryDirectory() as tmp:
            result = run(args.root.resolve(), Path(tmp))
    print(json.dumps(result, indent=2, sort_keys=True))
