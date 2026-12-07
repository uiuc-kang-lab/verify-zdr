"""Verify the receipt send and local completion on the selected TCP source paths."""
import argparse
from concurrent.futures import ThreadPoolExecutor
import json
from pathlib import Path
import shutil
import tempfile

import check_general_receipt as previous
import stage_receipt_tcp_projection as tcp
import stage_tcp_receipt_policy as policy

HERE = Path(__file__).resolve().parent
SOURCE = previous.route.previous.joint.ROOT
PRIOR = Path(previous.__file__).resolve().with_name('general-receipt-evidence.json')
PRIOR_SHA = '685b8da45148a301340cffc1d4baed376baa80552f679eafcccca15a34b17abb'
NATIVE = SOURCE / 'proof/receipt-native-cuts/evidence.json'
NATIVE_SHA = '543e7d09a95843d4f5ac927e5d3dc2839cbc2f6ee4b349af56fcba286b517810'
ELF_CHECK = NATIVE.with_name('check.py')
ELF_CHECK_SHA = '4cd8331c281e720a033bc9e18c95c63ec350b726ea312ed3b2abbf6850551a3a'
CUT = HERE / 'tcp_receipt_cut.rs'
TOP = previous.top
source_hashes = previous.previous.prior.source_hashes
CUT_BODIES = 6


def stage(work):
    parent = previous.route.receipt(PRIOR, PRIOR_SHA)
    ancestor, nodes, counts, changed, pins, files = previous.stage(work)
    if (parent['predecessor_sha256'] != previous.PIN or parent['issued_game_sha256'] != ancestor['issued_game_sha256']
            or parent['verified'] != counts or parent['new_trees_sha256'] != previous.identity.tree_manifest(nodes, changed)
            or parent['qualified_affected'] != {n:counts[n] for n in changed}
            or parent['source_sha256'] != source_hashes(files)
            or parent['dependency_closure'] != previous.route.previous.joint.inputs(nodes)):
        raise ValueError('different adaptive receipt proof')
    if previous.route.sha(NATIVE) != NATIVE_SHA:
        raise ValueError('different native receipt writer proof')
    elf = json.loads(NATIVE.read_bytes())
    for path, digest in elf['source_inputs_sha256'].items():
        if previous.route.sha(SOURCE / path) != digest:
            raise ValueError('different ARM64 predecessor ' + path)
    if (previous.route.sha(ELF_CHECK) != ELF_CHECK_SHA or elf['schema'] != 'selected-arm64-returned-receipt-cuts-v1'
            or any(elf[role]['native_flush_syscalls'] != 0 for role in ('original','revised'))
            or elf['software_cuts']['header'] != '00000020' or elf['software_cuts']['body_bytes'] != 32):
        raise ValueError('different selected ARM64 receipt cuts')
    root = nodes[TOP][0]
    tcp.route(root)
    policy.route(root)
    dest = root.with_name(CUT.name)
    if dest.exists():
        raise ValueError('TCP peer cut already staged')
    shutil.copyfile(CUT, dest)
    with root.open('a') as out:
        out.write('\npub mod tcp_receipt_cut;\n')
    counts[TOP] += tcp.BODIES + policy.BODIES + CUT_BODIES
    files = [Path(__file__), PRIOR, NATIVE, ELF_CHECK, CUT, *tcp.INPUTS, *policy.INPUTS]
    return parent, nodes, counts, [TOP], pins, files


def replay(work, imports):
    parent, nodes, counts, changed, pins, files = stage(work)
    trees = previous.identity.tree_manifest(nodes, changed)
    sources = source_hashes(files)
    # Recheck the preceding receipt host contract before using it at the top level.
    rebuild = ['mixed_receipt', TOP]
    with ThreadPoolExecutor(max_workers=2) as pool:
        ordinary = pool.submit(previous.route.cargo, work, nodes, parent['ordinary_cargo_check_registry'])
        previous.identity.verify(work, nodes, counts, rebuild, previous.route.qualified_tools(parent), imports, pins)
        packages = ordinary.result()
    if previous.identity.tree_manifest(nodes, changed) != trees or source_hashes(files) != sources:
        raise ValueError('source changed during TCP qualification')
    return {'predecessor_sha256': PRIOR_SHA, 'native_elf_cut_sha256': NATIVE_SHA, 'verified': counts,
            'new_trees_sha256': trees, 'qualified_affected': {n:counts[n] for n in changed},
            'rechecked_imports': {'mixed_receipt': counts['mixed_receipt']},
            'dependency_closure': previous.route.previous.joint.inputs(nodes), 'source_sha256': sources,
            'ordinary_cargo_target': TOP, 'ordinary_cargo_check_registry': packages,
            **{k:parent[k] for k in ('tools_sha256','rustc_sha256','public_checkpoint_sha256','issued_game_sha256')}}


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--exports', type=Path, help='authenticated compiled imports from the general receipt proof')
    p.add_argument('--work', type=Path, help='create this directory and retain the staged sources and compiler exports')
    args = p.parse_args()
    if args.work:
        args.work.mkdir()
        result = replay(args.work.resolve(), args.exports)
    else:
        with tempfile.TemporaryDirectory() as tmp:
            result = replay(Path(tmp), args.exports)
    print(json.dumps(result, indent=2, sort_keys=True))
