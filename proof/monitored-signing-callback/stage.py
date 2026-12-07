"""Compose the two verified source stages at the shared client projection."""
import hashlib
import json
from pathlib import Path
import re
import runpy
import shutil
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
BASE=ROOT/'proof/client-approval-query-origin'
ONLINE=ROOT/'proof/online-signing-adapter'
MONITOR=ROOT/'proof/incremental-signing-monitor'


def files(lib):
    return {p.relative_to(lib.parent):p.read_bytes() for p in lib.parent.rglob('*.rs')}


def require(condition,message):
    if not condition:
        raise ValueError(message)


def checked_snapshot(directory, tree):
    receipt = json.loads((directory / 'evidence.json').read_bytes())
    for name, expected in receipt['staged_modules_sha256'].items():
        file = Path(name if name.endswith('.rs') else name + '.rs')
        require(file in tree and hashlib.sha256(tree[file]).hexdigest() == expected,
                'different predecessor module ' + str(Path(directory.name) / file))


def compose(base, left, right):
    result = {}
    for name in sorted(base.keys() | left.keys() | right.keys()):
        original = base.get(name)
        online = left.get(name)
        monitor = right.get(name)
        require(original is None or (online is not None and monitor is not None),
                'parent deleted module ' + str(name))
        if online == monitor:
            result[name] = online
        elif online == original:
            result[name] = monitor
        elif monitor == original:
            result[name] = online
        else:
            require(name == Path('lib.rs') and original is not None
                    and online.startswith(original) and monitor.startswith(original),
                    'incompatible source changes ' + str(name))
            online_add = online[len(original):]
            monitor_add = monitor[len(original):]
            declarations = [row.strip() for row in (online_add + monitor_add).splitlines() if row.strip()]
            require(all(re.fullmatch(rb'pub mod [a-z][a-z0-9_]*;', row) for row in declarations)
                    and len(set(declarations)) == len(declarations), 'ambiguous crate-root append')
            result[name] = original + online_add + monitor_add
    return result


def stage(work):
    work.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=work) as temp:
        scratch = Path(temp)
        trees = []
        for directory in (BASE, ONLINE, MONITOR):
            build = runpy.run_path(str(directory / 'check.py'))['stage']
            tree = files(build(scratch / directory.name))
            checked_snapshot(directory, tree)
            trees.append(tree)
        baseline, online, monitor = trees
        joined = compose(baseline, online, monitor)

    root = work / 'boundary'
    root.mkdir()
    for name, data in joined.items():
        destination = root / name
        destination.parent.mkdir(exist_ok=True, parents=True)
        destination.write_bytes(data)
    guard_proof_imports(root)
    materialize(root, baseline, online)
    additions = {
        'signing_key_identity.rs': ROOT / 'proof/signing-key-identity/signing_key_identity.rs',
        'field.rs': ROOT / 'proof/signing-key-identity/field.rs',
        'monitored_signing_callback.rs': HERE / 'wrapper.rs',
        'monitored_signing_positions.rs': HERE / 'positions.rs',
    }
    for filename, source in additions.items():
        require(not (root / filename).exists(), 'conflicting joined module ' + filename)
        shutil.copyfile(source, root / filename)
    with (root / 'lib.rs').open('a') as output:
        output.write('\npub mod signing_key_identity;\npub mod monitored_signing_callback;\npub mod monitored_signing_positions;\n')
    return root / 'lib.rs'


def guard_proof_imports(root):
    # The proof parents were verified together but not compiled as an erased
    # executable crate. Only ghost modules/imports refer to missing ghost names.
    guards = (
        ('lib.rs', 'pub mod receipt_owner_signing;', 'receipt_owner_signing.rs'),
        ('lib.rs', 'pub mod receipt_owner_advantage;', 'receipt_owner_advantage.rs'),
        ('report_trace.rs', 'use super::{accounted,', 'report_trace.rs'),
        ('receipt_registry_law.rs', 'use crate::{attestation_acceptance as att,', 'receipt_registry_law.rs'),
    )
    for name, marker, article in guards:
        source = (root / article).read_text()
        if re.search(r'^\s*(?:pub\s+)?(?:exec\s+)?fn\s+', source, re.M):
            raise ValueError('executable function entered proof-only article ' + article)
        path = root / name
        data = path.read_text()
        if data.count(marker) != 1:
            raise ValueError('different ghost import or registration ' + marker)
        path.write_text(data.replace(marker, '#[cfg(verus_keep_ghost)]\n' + marker))


def materialize(root,baseline,left):
    # Append a specialization to each independently staged online source file.
    # The direct-call family and surrounding production-facing source stay byte-identical.
    names=('p384_signature','attestation_path','attestation_acceptance','nitro_client','client','offer_qualification')
    for module in names:
        file=Path(module+'.rs')
        if not left[file].startswith(baseline[file]): raise ValueError('non-append online source '+module)
        extra=left[file][len(baseline[file]):].decode()
        alias='use crate::online_signing_adapter as online;'
        if extra.count(alias)!=1: raise ValueError('changed online import '+module)
        extra=extra.replace(alias,'use crate::monitored_signing_callback as audit;')
        extra=extra.replace('_online','_monitored').replace('online::Port<K,O>','audit::Port<K,O>')
        extra=extra.replace('final(port).base==old(port).base,',
                            'final(port).anchor==old(port).anchor,final(port).base==old(port).base,')
        extra=extra.replace('invariant port.base==old(port).base,',
                            'invariant port.anchor==old(port).anchor,port.base==old(port).base,')
        if module=='p384_signature':
            extra=extra.replace('requires old(port).oracle.pending()', 'requires old(port).coherent(),old(port).oracle.pending()')
            old='ensures online::dispatched'
            new='ensures final(port).coherent(),final(port).trace()==if valid(signature@) {\n            old(port).trace().push(audit::event(online::Exchange{key:K::identity(point@),message:raw@,signature:signature@,answer}))\n        }else{old(port).trace()}, online::dispatched'
            extra=extra.replace(old,new)
            old='online::append::<K>(port.base@,log@,row);'
            extra=extra.replace(old,old+' audit::event_append::<K>(port.anchor@,log@,row);')
        with (root/file).open('a') as f:f.write(extra)
