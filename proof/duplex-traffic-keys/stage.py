"""Combine the existing duplex source observer with the handshake constructor."""
from pathlib import Path
import hashlib
import json
import runpy
import shutil
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
DUPLEX = HERE.parent / 'duplex-application-response'
HANDOFF = HERE.parent / 'noise-packets'


DUPLEX_HASH = '8052fd3fd2b0220f0528ba232f84d5d2c22f0b79efb301946cd574d2fceee6d2'
HANDOFF_HASH = '58d45950b5ca9794e322d9f8fb0aefd4b5e6d6787405ea8827d9fb5519b0e8a7'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(work):
    receipt = DUPLEX / 'evidence.json'
    if sha(receipt) != DUPLEX_HASH:
        raise ValueError('different duplex application proof')
    duplex = runpy.run_path(str(DUPLEX / 'stage.py'))
    lib = duplex['stage'](work / 'application')
    for name, expected in json.loads(receipt.read_bytes())['staged_modules_sha256'].items():
        if sha(lib.parent / name) != expected:
            raise ValueError('different duplex module ' + name)
    return extend(lib,work)


def in_item(source, start, end, before, after):
    lo = source.index(start)
    hi = source.index(end, lo)
    section = source[lo:hi]
    if section.count(before) != 1:
        raise ValueError('unexpected proof anchor in ' + start)
    return source[:lo] + section.replace(before,after) + source[hi:]


def extend(lib,work):
    if sha(HANDOFF/'source_transport_handoff_evidence.json') != HANDOFF_HASH:
        raise ValueError('different source handoff proof')
    if any(lib.with_name(n).exists() for n in ('traffic.rs','traffic_application.rs','source_transport_handoff.rs')):
        raise ValueError('traffic extension already present')
    duplex = runpy.run_path(str(DUPLEX / 'stage.py'))
    sys.path.insert(0, str(HANDOFF))
    try:
        handoff = runpy.run_path(str(HANDOFF / 'check_source_transport_handoff.py'))
    finally:
        sys.path.pop(0)
    reference = handoff['stage'](work / 'handoff').parent
    pinned = json.loads((HANDOFF/'source_transport_handoff_evidence.json').read_bytes())
    for name in ('source_transport_handoff.rs','noise_nk.rs','composition.rs','freshness.rs'):
        if sha(reference/name) != pinned['staged_sha256'][name]:
            raise ValueError('different source handoff module ' + name)
    for name in ('noise_nk.rs', 'composition.rs', 'freshness.rs'):
        target = lib.with_name(name)
        if target.read_bytes() != (ROOT / 'tee/boundary/src' / name).read_bytes():
            raise ValueError('incompatible staged source ' + name)
        shutil.copyfile(reference / name, target)
    channel = lib.with_name('noise_nk.rs')
    source = channel.read_text()
    before = 'final(self).received()==old(self).received(),final(self).receive_used()==old(self).receive_used(),final(self).send_used(),'
    after = before + '\n            final(self).receive_counter()==old(self).receive_counter(),'
    channel.write_text(in_item(source, 'pub fn seal_once(&mut self', 'let used=self.sent;', before, after))
    pair = (reference / 'source_transport_handoff.rs').read_text()
    anchor = '    pub open spec fn stable_keys('
    if pair.count(anchor) != 1:
        raise ValueError('handshake constructor source changed')
    prefix = pair.split(anchor)[0]
    original = '''forall|k:Seq<u8>,ad:Seq<u8>,m:Seq<u8>| k.len()==32 && m.len()<=65519 ==>
        #[trigger] P::open_model(k,0,ad,P::seal_model(k,0,ad,m))==Some(m)'''
    restricted = '''forall|k:Seq<u8>,ad:Seq<u8>| k.len()==32 && ad.len()==32 ==>
        #[trigger] P::open_model(k,0,ad,P::seal_model(k,0,ad,Seq::empty()))==Some(Seq::empty())'''
    prefix = duplex['once'](prefix, original, restricted)
    lib.with_name('source_transport_handoff.rs').write_text(prefix + (HERE / 'pair.rs').read_text())
    shutil.copyfile(HERE / 'traffic.rs',lib.with_name('traffic.rs'))
    with lib.open('a') as out:
        out.write('\n#[cfg(verus_keep_ghost)] pub mod traffic;\n')
        out.write('#[cfg(verus_keep_ghost)] pub mod source_transport_handoff;\n')
    client = lib.with_name('client.rs')
    a = '&& a.transport().received()==self.transport().received()'
    client.write_text(in_item(client.read_text(), 'pub fn request(mut self,', 'Ok((Awaiting {', a,
        a + '\n                && crate::traffic::unchanged(self.transport(),a.transport())'))
    effects = lib.with_name('effects.rs')
    a = '&& after.received()==session.transport().received()'
    effects.write_text(in_item(effects.read_text(), 'pub fn request<I:Io,T:Transport,D:Hash>', 'let ghost before=session.transport();', a,
        a + '\n                && crate::traffic::unchanged(session.transport(),after)'))
    session = lib.with_name('attested_client_session.rs')
    source = session.read_text()
    a = '&& #[trigger] t.incoming(encrypted_response)==Some(response)'
    source = in_item(source, "pub fn authorize<'a,", "let ghost h=History", a, '&& crate::traffic::unchanged(send,t)\n        ' + a)
    a = '&&& next.received()==start.received() && next.sent()==start.sent().push(h.request)'
    session.write_text(in_item(source, 'pub open spec fn delivered<', 'proof fn signed_session', a, a + '\n    &&& crate::traffic::unchanged(start,next)'))
    shutil.copyfile(HERE / 'application.rs',lib.with_name('traffic_application.rs'))
    with lib.open('a') as out:
        out.write('\n#[cfg(verus_keep_ghost)] pub mod traffic_application;\n')
    return lib
