"""Join the source handshake and addressed scheduler before moving a resident pair."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_protected_handoff as history
import check_source_transport_handoff as production
from check_executable_observer import capture, sha, strict

HERE, ROOT = history.HERE, history.ROOT
ARTICLE = HERE / 'resident_admission.rs'
SOURCE = HERE / 'source_transport_handoff_evidence.json'
HANDOFF = HERE / 'protected_handoff_evidence.json'


def predecessor(path, expected):
    if sha(path) != expected:
        raise ValueError(f'different handoff proof: {path.name}')
    evidence = json.loads(path.read_bytes())
    for name, digest in evidence['input_sha256'].items():
        if sha(ROOT/name) != digest:
            raise ValueError(f'different predecessor input: {name}')
    return evidence


def once(text, anchor, replacement):
    if text.count(anchor) != 1:
        raise ValueError('changed source anchor: ' + anchor)
    return text.replace(anchor, replacement)


def stage(work):
    local = predecessor(SOURCE, '58d45950b5ca9794e322d9f8fb0aefd4b5e6d6787405ea8827d9fb5519b0e8a7')
    addressed = predecessor(HANDOFF, 'efdb01fc68e08370c45ca12e9e1ef2c90a389462160f1bdfec80b8d65d6d97b4')
    original = history.stage_boundary(work)
    boundary = production.stage(work)
    sources={str(p.relative_to(boundary.parent)):sha(p) for p in boundary.parent.rglob('*.rs')}
    if sources != local['staged_sha256'] or sha(original.with_name('noise_nk.rs')) != addressed['staged_noise_nk_sha256']:
        raise ValueError('different staged production boundary')
    old = (history.BOUNDARY/'noise_nk.rs').read_text()
    extended = original.with_name('noise_nk.rs').read_text()
    if not extended.startswith(old):
        raise ValueError('handshake history changed the production Noise implementation')
    with boundary.with_name('noise_nk.rs').open('a') as dst:
        dst.write(extended[len(old):])
    pair = boundary.with_name('source_transport_handoff.rs')
    with pair.open('a') as dst:
        dst.write((HERE/'resident_admission_borrows.rs').read_text())
    pool = pair.with_suffix('')/'pool.rs'
    clause = 'out.is_some()==(id<old(self).rows().len() && (old(self).rows()[id as int] matches Resident::Application(p) && p.stage()==Phase::Request)),'
    text = once(pool.read_text(), 'ensures final(self).valid(),out matches Some(p) ==> p.valid()',
                'ensures '+clause+' final(self).valid(),out matches Some(p) ==> p.valid()')
    pool.write_text(text+(HERE/'resident_admission_pool.rs').read_text())
    scheduler = history.stage(work / 'packet')
    if {p.name:sha(p) for p in scheduler.parent.glob('*.rs')} != addressed['staged_sha256']:
        raise ValueError('different staged public scheduler')
    text = scheduler.read_text().split('    pub fn protect(',1)[1].split('    pub fn status(',1)[0]
    start = text.index('        if s.sessions.registered_context(attempt)')
    construct = text.index('        proof {', start)
    ready = once(text[start:construct], 'return None;', 'return Err(s);')
    body = text[construct:text.rindex('\n    }')]
    body = once(body, 'Some(PrivateOwner{conversation:Self{', 'Ok(PrivateOwner{conversation:ProtectedConversation{')
    join = once(ARTICLE.read_text(),'    /* SCHEDULER_READINESS */',ready.rstrip())
    join = once(join,'    /* VERIFIED_OWNER_CONSTRUCTION */',body)
    with scheduler.open('a') as dst:
        dst.write(join)
    return boundary,scheduler


def erased(work, verus, boundary, scheduler):
    from check_flight_history import dependencies
    fixture=work/'erased'
    fixture.mkdir()
    lookup=['-L',f'dependency={verus.parent}','-L',f'dependency={fixture}']
    def library(name, source, *extra):
        capture(['rustc','--edition=2021','--crate-name',name,'--crate-type','rlib','--out-dir',fixture,
                 *lookup,'--extern',f'vstd={verus.parent}/libvstd.rlib',*extra,source],fixture)
        return ['--extern',f'{name}={fixture}/lib{name}.rlib']
    outer=library('confined_boundary',boundary)
    dummy=library('length_dummy',HERE/'length_dummy.rs',*outer)
    driver=library('application_scheduler',scheduler,*outer)
    for name in ('memory','noise'):
        shutil.copyfile(ROOT/f'tee/src/{name}.rs',fixture/f'{name}.rs')
    game=(HERE/'snow_traffic.rs').read_text()
    game=once(game,'fn seed(role:', 'pub(crate) fn seed(role:')
    eight='let prologue = u64::try_from(call.context).unwrap().to_be_bytes();'
    if game.count(eight)!=2:
        raise ValueError('different game prologue setup')
    # Production NK consumes a 32-byte binding. Use the full digest for both
    # the independent Snow game and the honest source endpoint in this fixture.
    game=game.replace(eight,'let prologue = digest(&u64::try_from(call.context).unwrap().to_be_bytes());')
    (fixture/'snow_traffic.rs').write_text(game)
    shutil.copyfile(HERE/'resident_admission_vectors.rs',fixture/'main.rs')
    (fixture/'Cargo.toml').write_text(f"""
[package]
name = "resident-admission"
version = "0.1.0"
edition = "2021"
[[bin]]
name = "resident-admission"
path = "main.rs"
[dependencies]
curve25519-dalek = {{ version = "=4.1.3", default-features = false }}
sha2 = "=0.10.9"
zeroize = "=1.8.2"
snow = {{ path = {json.dumps(str(ROOT/"tee/vendor/snow"))}, default-features = false, features = ["default-resolver", "use-chacha20poly1305", "use-curve25519", "use-sha2", "use-getrandom"] }}
""")
    lock=ROOT/'tee/Cargo.lock'
    shutil.copyfile(lock,fixture/'Cargo.lock')
    capture(['cargo','metadata','--offline','--format-version=1'],fixture)
    selected=dependencies(fixture/'Cargo.lock')
    if not selected or not selected <= dependencies(lock):
        raise ValueError('runtime resolved an unqualified dependency')
    capture(['cargo','rustc','--quiet','--release','--locked','--offline','--bin','resident-admission',
             '--target-dir',fixture/'target','--',*lookup,*outer,*dummy,*driver],fixture)
    _,report=capture([fixture/'target/release/resident-admission'],fixture)
    want='2 protected deliveries, 4 interleaved pairs, 9 rejected admissions restored both books'
    if report.strip()!=want:
        raise ValueError('missing resident handoff case')
    return {'coverage':want,'registry_packages':len(selected),'game_harness_sha256':sha(fixture/'snow_traffic.rs')}


def negatives(work,scheduler,flags):
    changes={
        'use context as resident slot':('let Some(pair)=pool.fresh_ref(attempt)', 'let Some(pair)=pool.fresh_ref(context)'),
        'ignore the addressed handshake': ('if !s.joins_endpoints(attempt,context,cc,sc) { return Err(s); }',
                                          'if false { return Err(s); }'),
        'use another resident after validation':('let pair=pool.take_ready(attempt).unwrap();',
                                                 'let pair=pool.take_ready(context).unwrap();'),
        'give client the responder transport':('let (client,service)=pair.into_channels();',
                                               'let (service,client)=pair.into_channels();'),
    }
    original=scheduler.read_text()
    for label,(before,after) in changes.items():
        scheduler.write_text(once(original,before,after))
        try:
            targeted=[arg for arg in flags if arg!='--no-cheating']
            result,log=capture([*targeted,'--verify-root','--verify-function','admit_resident',scheduler],work,ok=False)
        finally:
            scheduler.write_text(original)
        lines=re.findall(r'^error: (?:postcondition not satisfied|precondition not satisfied|assertion failed)\n'
                         r'\s*--> [^\n]*application_scheduler\.rs:(\d+):',log,re.M)
        start=original[:original.index('pub fn admit_resident')].count('\n')+1
        if (not result or not any(int(line)>=start for line in lines)
            or '0 verified, 1 errors (partial verification with `--verify-*`)' not in log
            or re.search(r'timed out|resource limit|error\[E',log,re.I)):
            raise ValueError('unexpected result of '+label+'\n'+log)
    return list(changes)


def check(work, verus):
    boundary,scheduler=stage(work)
    tool_hashes=json.loads(HANDOFF.read_bytes())['tools_sha256']
    if any(sha(verus.parent/name)!=digest for name,digest in tool_hashes.items()):
        raise ValueError('different verifier toolchain')
    build=work/'compiled'
    build.mkdir()
    base=[verus,'--crate-type','lib','--no-cheating','--triggers-mode','silent','--num-threads','4','--out-dir',build]
    count = strict([*base,'--crate-name','confined_boundary','--compile','--export',build/'boundary.vir',boundary],work)
    flags=[*base,'--crate-name','resident','--import',f'confined_boundary={build}/boundary.vir',
           '--extern',f'confined_boundary={build}/libconfined_boundary.rlib']
    joined=strict([*flags,scheduler],work)
    rejected=negatives(work,scheduler,flags)
    observation=erased(work,verus,boundary,scheduler)
    sources=[Path(__file__),ARTICLE,SOURCE,HANDOFF,HERE/'resident_admission_vectors.rs',HERE/'snow_traffic.rs',
             ROOT/'tee/src/noise.rs',ROOT/'tee/src/memory.rs',ROOT/'tee/Cargo.lock',HERE/'resident_admission_borrows.rs',HERE/'resident_admission_pool.rs',
             Path(production.__file__),Path(history.__file__)]
    return {'tools_sha256':tool_hashes,'erased_vectors':observation,'verified_production_boundary':count,'verified_joined_scheduler':joined,'rejected_controls':rejected,
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in sources},
            'compiled_sources':{str(p.relative_to(boundary.parent)):sha(p) for p in sorted(boundary.parent.rglob('*.rs'))},
            'scheduler_sources':{p.name:sha(p) for p in sorted(scheduler.parent.glob('*.rs'))}}


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--verus',default=os.getenv('ZDR_VERUS'),type=Path)
    args=p.parse_args()
    if not args.verus:
        p.error('source scripts/env.sh or pass --verus')
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(check(Path(tmp),args.verus.resolve()),indent=2,sort_keys=True))
