from pathlib import Path
import importlib.util
import hashlib
import json
import shutil
import sys

HERE = Path(__file__).resolve().parent


def load(path):
    sys.path.insert(0, str(path.parent))
    s = importlib.util.spec_from_file_location('prior_stopped_ring_build', path)
    m = importlib.util.module_from_spec(s)
    s.loader.exec_module(m)
    return m


def between(src, a, b):
    assert src.count(a) == 1 and src.count(b) == 1, (a, b)
    return src[src.index(a):src.index(b)]


def audited(nk):
    original = between(nk, 'pub fn finish_responder<P:', '/// The compatibility handshake API').rstrip()
    head, body = original.split('\n{\n', 1)
    first = 'let ephemeral=match r.p.generate(){Some(e)=>e,None=>return None};'
    assert body.count(first) == 1
    witness = '\n    proof { *picked=Ghost(Some(ephemeral.view())); }'
    body2 = body.replace(first, first+witness)
    head = head.replace('fn finish_responder', 'fn finish_recorded').replace(
        'second:&mut[u8;48])', 'second:&mut[u8;48],picked:&mut Ghost<Option<Seq<u8>>>)')
    head = head.replace("        read_relation::<P>(r.chaining()",
                        "        final(picked)@==Some(ephemeral) && read_relation::<P>(r.chaining()")
    assert body2.replace(witness, '') == body
    return head+'\n{\n'+body2


def stage(root, work, v):
    parent = load(root/'proof/stopped-ring-schedule/ring_stage.py')
    _, entry, flags = parent.stage(root, work, v)
    digest = hashlib.sha256(entry.read_bytes()).hexdigest()
    pinned = json.loads((root/'proof/stopped-ring-schedule/evidence.json').read_bytes())
    if digest != pinned['staged_entry_sha256']:
        raise ValueError("different bounded stopped reader crate")
    src = root/'tee/boundary/src'
    dest = entry.parent
    verus = 'use vstd::prelude::*;\nverus! {\n'
    co = (src/'composition.rs').read_text()
    (dest/'composition.rs').write_text(verus+between(co,
                                                     '#[derive(Debug, PartialEq, Eq)]', '/// Producer proof obligation:')+'}\n')
    hs = (src/'handshake.rs').read_text()
    (dest/'handshake.rs').write_text(hs.split('pub fn initiate<')[0]+'}\n')
    fs = (src/'freshness.rs').read_text()
    (dest/'freshness.rs').write_text(fs.split('pub struct Budget')[0]+'}\n')
    off = (src/'offer.rs').read_text()
    (dest/'offer.rs').write_text(verus+between(off, 'pub open spec fn word(', 'pub fn digest(')+'}\n')
    shutil.copyfile(src/'noise_encoding.rs', dest/'noise_encoding.rs')
    nk = (src/'noise_nk.rs').read_text()
    (dest/'noise_nk.rs').write_text(nk+'\nverus! {\n'+audited(nk)+'\n}\n')
    with entry.open('a') as output:
        for name in ('composition', 'freshness', 'handshake', 'offer', 'noise_encoding', 'noise_nk'):
            output.write(f'\npub mod {name};\n')
        for f in ('generate.rs', 'emit.rs'):
            shutil.copyfile(HERE/f, dest/('this_'+f))
            output.write(f'\ninclude!("this_{f}");\n')
    return entry, flags
