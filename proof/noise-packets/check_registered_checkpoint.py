"""Replay checkpoint admission and private account histories on one scheduler."""
import argparse
import json
import os
from pathlib import Path
import re
import tempfile

import check_checkpoint_port as cp
import check_shared_port_history as reg

HERE, ROOT = cp.HERE, cp.ROOT
CP_RECEIPT = HERE / 'checkpoint_port_evidence.json'
REG_RECEIPT = HERE / 'shared_port_history_evidence.json'
CHECKPOINT_SHA = '8f7cdfb9f2fac7b5e24970e49e18580739e328b9f54642c702d420c1ef0902f2'
ARTICLE = HERE / 'registered_checkpoint.rs'
PREPARE = HERE / 'registered_checkpoint_prepare.rs'
once = cp.events.once


def extend_registry(s):
    old = s.parent / 'private_ports/ideal_port_events.rs'
    marker = '&&& final(self).log()==old(self).log().push(Event::Connect(g,p.receiver().session(),p.receiver().transcript()))'
    origin = '''
                &&& a<old(pool).rows().len()
                &&& old(pool).rows()[a as int] matches Resident::Application(pair)
                    && final(self).log().last()==Event::Connect(g,pair.client().session(),pair.client().transcript())'''
    old.write_text(once(old.read_text(), marker, marker + origin))
    table = old.with_suffix('') / 'shared_port_history.rs'
    marker = '&&& for_grant(final(self).log(),g)==seq![final(self).log().last()] && final(self).log().last() is Connect'
    code = once(table.read_text(), marker, marker + origin.replace('==Event::Connect', '==PrivateEvent::Connect'))
    table.write_text(strengthen_delivery(code))


def strengthen_delivery(code):
    marker = 'let k=self.binding().seat() as int;let row=final(r).rows()[k];'
    return once(code, marker, marker + '\n                    &&& 0<=k<final(r).rows().len() && row.binding()==self.binding()')



def extend_producer(root):
    path = root.with_name('checkpoint_port.rs')
    original = path.read_text()
    lib = once(root.read_text(), '#[cfg(verus_keep_ghost)] pub mod checkpoint_port;', 'pub mod checkpoint_port;')
    root.write_text(once(lib, '#[cfg(verus_keep_ghost)]\npub mod startup;', 'pub mod startup;'))
    for ghost_import in ('use confined_inference::decoder::bf16_weights;', 'use crate::startup;'):
        original = once(original, ghost_import, '#[cfg(verus_keep_ghost)] ' + ghost_import)
    declaration, tail = original.split('pub fn admit<', 1)
    signature, body = tail.split('{\n    let Approved{', 1)
    prefix, following = body.split('    ledger.connect(registrar,pool,slot,context,handler,id,mr as usize,ms as usize)\n}', 1)
    # Extract the upstream preparation body once. Both entry points call it.
    shared = once(PREPARE.read_text(), '// ORIGINAL_ADMISSION_PREPARATION', '    let Approved{' + prefix.rstrip())
    direct = '''{
    let (handler,mr,ms)=prepare(pool,slot,loaded,cache,buffers,cancelled,token)?;
    ledger.connect(registrar,pool,slot,context,handler,id,mr,ms)
}'''
    path.write_text(declaration + shared + '\npub fn admit<' + signature + direct + following
                    + '\npub mod registered_checkpoint;\n')
    mod = path.with_suffix('')
    mod.mkdir()
    (mod / 'registered_checkpoint.rs').write_text(ARTICLE.read_text())


def verify_parent(path, digest):
    if cp.sha(path) != digest:
        raise ValueError('changed parent evidence ' + str(path))
    data = json.loads(path.read_bytes())
    for name, expected in (data.get('parents_sha256', {}) | data['inputs_sha256']).items():
        if cp.sha(ROOT/name) != expected:
            raise ValueError('changed parent input ' + name)
    return data


def stage(work):
    registry = verify_parent(REG_RECEIPT, '91f0f011a6b8c6cdb0e8aee463d953db65041726c6411cbf62f94717cee45b2e')
    checkpoint = verify_parent(CP_RECEIPT, CHECKPOINT_SHA)
    b, s = reg.stage(work)
    if cp.tree(s.parent) != registry['staged_scheduler'] or cp.tree(b.parent) != registry['staged_boundary']:
        raise ValueError('changed registry stage')
    cp.extend_boundary(b)
    if cp.tree(b.parent) != checkpoint['staged_boundary']:
        raise ValueError('changed checkpoint boundary')
    extend_registry(s)
    root = cp.stage_model(work)
    if cp.tree(root.parent) != checkpoint['staged_producer']:
        raise ValueError('changed checkpoint producer')
    extend_producer(root)
    return b, s, root


def controls(w, v, root):
    path = root.with_name('checkpoint_port') / 'registered_checkpoint.rs'
    original = path.read_text()
    cases = {
        'skip deployment pin at admission': ('admit', 'if !accepts::<L,K>(loaded)', 'if false'),
        'connect a different responder context': ('admit', 'pool,slot,context,pins,id', 'pool,slot,slot,pins,id'),
        'invoke model on another request': ('invoke', 'self.model.invoke(q,o)', 'self.model.invoke(&[],o)'),
        'omit pin from completion permission': ('owner', 'self.pinned() && self.model.allowed(q,o,c)', 'self.model.allowed(q,o,c)'),
        'deny genuine hash collisions': ('classify', 'actual==selected || collision::<L>(actual,selected)', 'actual==selected'),
        'explain a different request body': ('owner', 'let request=seq![1u8]+g.request_id()+body;', 'let request=seq![1u8]+g.request_id()+Seq::<u8>::empty();'),
        'return a qualified receipt as unmatched': ('deliver', 'let out=port.deliver(r);',
            'let out=match port.deliver(r){Some(Delivered::Qualified(p))=>Some(Delivered::Unmatched(p)),other=>other};'),
    }
    rejected = {}
    for name,(method,old,new) in cases.items():
        path.write_text(once(original, old, new))
        try:
            flags = [arg for arg in cp.producer(w,v) if arg != '--no-cheating']
            rc, log = cp.capture([*flags,'--verify-only-module','checkpoint_port::registered_checkpoint',
                                  '--verify-function','*'+method,root], w, ok=False)
        finally:
            path.write_text(original)
        reasons = re.findall(r'^error: (postcondition not satisfied|precondition not satisfied|assertion failed)\n', log, re.M)
        if (not rc or not reasons or 'registered_checkpoint.rs:' not in log
                or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',log,re.M)
                or re.search(r'rlimit|timed? ?out|resource limit|error\[E', log, re.I)):
            raise ValueError('missing semantic rejection ' + name + '\n' + log)
        rejected[name] = sorted(set(reasons))
    return rejected


def erased(w, v, boundary, scheduler, producer):
    from check_flight_history import dependencies
    f = w/'checkpoint-gate'
    f.mkdir()
    search=['-L',f'dependency={v.parent}','-L',f'dependency={f}']
    def library(name,source,*flags):
        cp.capture(['rustc','--edition=2021','--crate-type','rlib','--crate-name',name,'--out-dir',f,
                    *search,'--extern',f'vstd={v.parent}/libvstd.rlib',*flags,source],f)
        return ['--extern',f'{name}={f}/lib{name}.rlib']
    std=library('tokenizer_std_specs',ROOT/'proof/stdlib/src/lib.rs')
    model=library('confined_inference',ROOT/'src/lib.rs','--cfg','feature="decoder"','--cfg','feature="tokenizer"',*std)
    bound=library('confined_boundary',boundary)
    events=library('event_scheduler',scheduler,*bound)
    prod=library('confined_producer',producer,*std,*model,*bound,*events)
    (f/'main.rs').write_bytes((HERE/'registered_checkpoint_vectors.rs').read_bytes())
    lock = ROOT/'tee/Cargo.lock'
    (f/'Cargo.lock').write_bytes(lock.read_bytes())
    (f/'Cargo.toml').write_text('''[package]
name="registered-checkpoint-gate"
edition="2021"
version="0.1.0"
[[bin]]
name="registered-checkpoint-gate"
path="main.rs"
[dependencies]
sha2="=0.10.9"
''')
    cp.capture(['cargo','metadata','--offline','--format-version=1'],f)
    packages = dependencies(f/'Cargo.lock')
    if not packages or not packages <= dependencies(lock):
        raise ValueError('changed Cargo dependencies')
    cp.capture(['cargo','rustc','--release','--offline','--locked','--bin','registered-checkpoint-gate','--',
                *search,*prod,*bound],f)
    text = cp.capture([f/'target/release/registered-checkpoint-gate'],f)[1].strip()
    if text != 'two SHA-256 checkpoint receipts accepted by their own selection, both cross-selections rejected, both wrong model slots rejected':
        raise ValueError('missing deployment gate vector')
    return {'checkpoint_gate':text, 'registry_packages':len(packages)}


def report(v,b,s,r,counts,negative,runtime):
    files = [Path(__file__),Path(reg.__file__),Path(cp.__file__),ARTICLE,PREPARE,HERE/'registered_checkpoint_vectors.rs',
             HERE/'check_flight_history.py',ROOT/'tee/Cargo.lock']
    return {
        'parents_sha256':{str(p.relative_to(ROOT)):cp.sha(p) for p in (CP_RECEIPT,REG_RECEIPT)},
        'inputs_sha256':{str(p.resolve().relative_to(ROOT)):cp.sha(p) for p in files},
        'staged_boundary':cp.tree(b.parent),'staged_scheduler':cp.tree(s.parent),'staged_producer':cp.tree(r.parent),
        'tools_sha256':{n:cp.sha(v.parent/n) for n in ('verus','rust_verify','vstd.vir','z3')},
        'verified':counts,'semantic_controls':negative,'erased':runtime,
        'scope':'One source-level shared registry, concrete private delivery, and one public deployment model digest. '
                'A qualified record is permitted under the selected checkpoint or supplies a distinct authenticated suffix with the same hash. '
                'Platform, release identity, primitive, and numerical premises remain external.'
    }


def run(w,v):
    b,s,r=stage(w)
    counts=cp.events.model_export(w,v)
    counts['boundary']=cp.boundary(w,v,b)
    counts['registry']=cp.strict([*cp.events.flags(w,v),'--no-cheating','--compile','--export',w/'events.vir',s],w)
    counts['registered_checkpoint_producer']=cp.strict([*cp.producer(w,v),'--compile',r],w)
    return report(v,b,s,r,counts,controls(w,v,r),erased(w,v,b,s,r))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    a=p.parse_args()
    if not a.verus:p.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory(prefix='registered-checkpoint-') as tmp:
        value=run(Path(tmp),a.verus.resolve())
    print(json.dumps(value,indent=2,sort_keys=True))
