"""Stage a two-open, two-registrar-admission ordinary Rust run of the delayed recipient API."""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys
import tomllib

HERE=Path(__file__).resolve().parent


def once(src,old,new):
    if src.count(old)!=1:
        raise ValueError('different source anchor: '+old)
    return src.replace(old,new)


def stage_fixture(work, root, late_stage):
    path=root/'proof/shared-responder-v2'
    sys.path[:0]=[str(late_stage),str(path)]
    import check_late_private_recipient as qualifier
    import check_owned_application as public
    source=work/'source'
    source.mkdir()
    archive,left,right,nodes=qualifier.stage(source)
    app=nodes['owned_application'][0]
    source_inputs={p.name:hashlib.sha256(p.read_bytes()).hexdigest() for p in (
        app, app.with_name('private_handshake_origin.rs'), app.with_name('borrowed_ideal_receipt.rs'),
        app.with_name('late_private_port.rs'), app.with_name('retry_private_port.rs'),
        nodes['application_scheduler'][0].parent/'private_ports/ideal_port_events.rs',
        root/'tee/Cargo.lock', root/'proof/shared-responder-v2/joint-private-retry-evidence.json',
        Path(__file__).resolve(), HERE/'late_vector.rs.in',
    )}
    cargo=work/'cargo'
    cargo.mkdir()
    needed=set()
    def add(name):
        if name in needed or name=='tokenizer_std_specs':return
        needed.add(name)
        for dep in nodes[name][1]:add(dep)
    add('owned_application')
    for name in needed:
        obj,deps=nodes[name]
        pkg=cargo/name
        pkg.mkdir()
        text=f'[package]\nname="{name}"\nversion="0.1.0"\nedition="2021"\n[lib]\npath={json.dumps(str(obj))}\n[dependencies]\n'
        text+=f'vstd={{path={json.dumps(str(root/".tools/verus-source/source/vstd"))}}}\n'
        text+=''.join(f'{dep}={{path="../{dep}"}}\n' for dep in deps if dep!='tokenizer_std_specs')
        if name=='confined_inference':text+='[features]\ndefault=["decoder","tokenizer"]\ndecoder=[]\ntokenizer=[]\n'
        (pkg/'Cargo.toml').write_text(text)
    manifest=f'''[package]
name="late-recipient"
version="0.1.0"
edition="2021"
[lib]
name="confined_tee"
path={json.dumps(str(root/'tee/src/lib.rs'))}
[[bin]]
name="late-recipient"
path="main.rs"
[dependencies]
sha2="=0.10.9"
curve25519-dalek={{version="=4.1.3",default-features=false}}
zeroize={{version="=1.8.2",features=["alloc"]}}
snow={{path={json.dumps(str(root/'tee/vendor/snow'))},default-features=false,features=["default-resolver","use-sha2","use-getrandom","use-chacha20poly1305","use-curve25519"]}}
'''
    (cargo/'Cargo.toml').write_text(manifest+''.join(f'{n}={{path="{n}"}}\n' for n in sorted(needed)))
    shutil.copyfile(root/'tee/Cargo.lock',cargo/'Cargo.lock')
    s=public.fixture()
    v2=s.split('struct Mail {')[0]+s[s.index('fn sizes('):s.index("type App<'p")]+s[s.index('type Deployment'):s.index("fn connect<'p")]+s[s.index('    assert_eq!(put(app, socket, 4)'):s.index('fn wire<')]
    v2=v2.replace("App<'_, '_, '_, H>","App<'_, '_, '_, '_, H>")
    connect_anchor='    assert_eq!(put(app, socket, 4), 32u32.to_be_bytes());'
    v2=once(v2,connect_anchor,"""fn connect_existing<H:owned_application::Checkpoint>(app:&mut App<'_,'_,'_,'_,H>,socket:usize,ctx:usize,
    offer:&[u8],n:u8,expected:&(Vec<u8>,Vec<u8>))->usize {
"""+connect_anchor)
    v2=once(v2,'    assert_eq!(app.server_receive(ctx, vec![0; 40]), Outcome::Waiting);','')
    v2=once(v2,'    let f = put(app, socket, 48);','    let f = put(app, socket, 48);assert_eq!(f,expected.0);')
    v2=once(v2,'    let v = app.second_bytes(ctx, 48);','    let v = app.second_bytes(ctx, 48);assert_eq!(v,expected.1);')
    (cargo/'main.rs').write_text(v2+(HERE/'late_vector.rs.in').read_text())
    old=root/'proof/noise-packets'
    past=(old/'resident_admission_vectors.rs').read_text().split('fn transfer(')[0]
    past=past.replace('use confined_boundary::','use ideal_port_boundary::')
    past=past.replace('mod memory;','#[path="old_memory.rs"] mod memory;').replace('mod noise;','#[path="old_noise.rs"] mod noise;').replace('mod snow_traffic;','#[path="old_traffic.rs"] mod snow_traffic;')
    past=once(past,'struct Sha;','pub(super) struct Sha;')
    past=once(past,'struct Answer;','pub(super) struct Answer;')
    past=once(past,'fn bootstrap(pool:', 'pub(super) fn bootstrap(pool:')
    past=once(past,'let binding=snow_traffic::digest(&(c as u64).to_be_bytes());','let binding=super::binding(c);')
    past=once(past,'if !different_source || a!=1 {assert_eq!(pool.emitted_flight(a).unwrap(),second[4..]);}', '''if !different_source || a!=1 {assert_eq!(pool.emitted_flight(a).unwrap(),second[4..]);}
        super::LEGACY_FLIGHTS.with(|x|assert!(x.borrow_mut().insert(a,(first[a][4..].to_vec(),second[4..].to_vec())).is_none()));''')
    (cargo/'legacy.rs').write_text(past)
    noise=(root/'tee/src/noise.rs').read_text().replace('use confined_boundary::','use ideal_port_boundary::').replace('crate::memory::','super::memory::')
    (cargo/'old_noise.rs').write_text(noise)
    shutil.copyfile(root/'tee/src/memory.rs',cargo/'old_memory.rs')
    oldgame=(old/'snow_traffic.rs').read_text().replace('crate::ports','super::ports').replace('use length_dummy::{from_length, Role};','use crate::{from_length,Role};')
    x=oldgame.index('fn seed(');y=oldgame.index('\n}',x)+2
    oldgame=oldgame[:x]+'''pub(super) fn seed(role:&[u8],ctx:usize,attempt:usize)->[u8;32]{
        match role {b"responder static"=>[super::super::server_seed(ctx);32],b"responder ephemeral"=>[super::super::server_seed(ctx)+1;32],
            b"initiator ephemeral"=>[super::super::coins(attempt);32],_=>unreachable!()}
    }'''+oldgame[y:]
    assert oldgame.count('let prologue = u64::try_from(call.context).unwrap().to_be_bytes();')==2
    oldgame=oldgame.replace('let prologue = u64::try_from(call.context).unwrap().to_be_bytes();','let prologue=crate::binding(call.context);')
    (cargo/'old_traffic.rs').write_text(oldgame)
    # Returned V2 marker sources are fixture-only snapshots; the ordinary scheduler crates are unchanged.
    (cargo/'native-inputs.json').write_text(json.dumps(source_inputs,sort_keys=True))
    return cargo


def replay(cargo,root,weights):
    subprocess.run(['cargo','metadata','--offline','--format-version=1'],cwd=cargo,check=True,stdout=subprocess.DEVNULL)
    def registry(path):
        return {(p['name'],p['version'],p['checksum']) for p in tomllib.loads(path.read_text())['package'] if 'source' in p and p['source'].startswith('registry+')}
    choice=registry(cargo/'Cargo.lock')
    if not choice or not choice <=registry(root/'tee/Cargo.lock'):raise ValueError('changed package versions')
    subprocess.run(['cargo','build','--release','--locked','--offline','--quiet'],cwd=cargo,check=True)
    output=subprocess.check_output([cargo/'target/release/late-recipient',weights],timeout=120,text=True)
    expected='Reverse old seats preserved both authenticated handshakes, both original grants and their byte-identical addressed request frames'
    if output.splitlines()!=[expected]:
        raise ValueError('unexpected native coverage: '+repr(output))
    return {'registry_packages':len(choice),'output':output.splitlines(),'source_sha256':json.loads((cargo/'native-inputs.json').read_text()),'fixture_sha256':{
        f:hashlib.sha256((cargo/f).read_bytes()).hexdigest() for f in ('main.rs','legacy.rs','old_noise.rs','old_traffic.rs','old_memory.rs')}}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__);cli.add_argument('--root',type=Path,default=Path.cwd())
    cli.add_argument('--weights',type=Path);cli.add_argument('--late-stage',type=Path,help='optional path to the canonical late-recipient checker during development');cli.add_argument('--work',type=Path,required=True)
    args=cli.parse_args();root=args.root.resolve();w=args.work.resolve();w.mkdir()
    print(json.dumps(replay(stage_fixture(w,root,args.late_stage.resolve() if args.late_stage else root/'proof/shared-responder-v2'),root,args.weights.resolve() if args.weights else root/'.tools/qwen3/weights.bf16'),indent=2,sort_keys=True))
