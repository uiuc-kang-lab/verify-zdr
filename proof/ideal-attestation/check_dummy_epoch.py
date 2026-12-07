#!/usr/bin/env python3
"""Check the one-use measured responder for synthetic honest traffic."""
import argparse
import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import tomllib

import check as base
import check_prelude as prelude


HERE, ROOT = base.HERE, base.ROOT
PACKETS = ROOT / 'proof/noise-packets'
TEMPLATE = HERE / 'dummy_epoch.rs.in'
VECTORS = HERE / 'dummy_epoch_vectors.rs'
DUMMY = PACKETS / 'length_dummy.rs'
SENDER = PACKETS / 'length-dummy-evidence.json'
PRELUDE = HERE / 'prelude-evidence.json'
MUTATIONS = {
    'ignore_request_contents': ('if !policy::same_bytes(&private[..length],expected.as_slice())', 'if false'),
    'ignore_approved_response_limit': ('body>ready.response as usize', 'false'),
    'seal_the_request_role': ('dummy::send(dummy::Role::Response,', 'dummy::send(dummy::Role::Request,'),
    'claim_write_success_on_failure': ('if !io.write_all(framed) {return Err(Error::Io);}',
                                       'if !io.write_all(framed) {return Ok(());}'),
    'substitute_approved_limits': ('let (request,response)=(epoch.request,epoch.response);',
                                   'let (request,response)=(epoch.response,epoch.request);'),
}


def stage(work):
    original, candidate, prefix = prelude.stage(work)
    template = TEMPLATE.read_text()
    if not candidate.rstrip().endswith('}\n}\n}'):
        raise ValueError('unrecognized measured-prelude module')
    path = work / 'src/effects.rs'
    prefix_source = original + '\n' + candidate.rstrip()[:-1]
    path.write_text(prefix_source + template + '\n}\n')
    dummy = DUMMY.read_text()
    if dummy.count('use confined_boundary::') != 2 or dummy.count('use vstd::prelude::*;') != 1:
        raise ValueError('unrecognized standalone sender imports')
    # Staging only relocates crate imports and makes alloc::Vec visible in the
    # no_std boundary. Both complete executable bodies are checked together.
    (work/'src/length_dummy.rs').write_text(dummy.replace('use confined_boundary::','use crate::')
        .replace('use vstd::prelude::*;', 'use alloc::vec::Vec;\nuse vstd::prelude::*;'))
    lib = work / 'src/lib.rs'
    lib.write_text(lib.read_text() + '\npub mod length_dummy;\n')
    apply_contract = ('from pathlib import Path\nimport sys\nfrom check_dummy_game import strengthen\n'
                      'path=Path(sys.argv[1])\npath.write_text(strengthen(path.read_text()))')
    subprocess.run([sys.executable, '-c', apply_contract, work/'src/noise_nk.rs'], cwd=PACKETS, check=True)
    return path, prefix_source, template, prefix


def verify_source(verus, work, path, prefix_source, template):
    args = [verus, '--crate-name', 'confined_boundary', '--crate-type', 'lib', '--triggers-mode', 'silent',
            '--num-threads', '4', '--rlimit', '60']
    count = base.strict([*args, '--no-cheating', work/'src/lib.rs'], work)
    refused = {}
    for name,(before,after) in MUTATIONS.items():
        if template.count(before) != 1:
            raise ValueError('ambiguous mutation: ' + name)
        path.write_text(prefix_source + template.replace(before,after) + '\n}\n')
        status, log = base.checked([*args, '--verify-module', 'effects::measured_prelude::dummy_epoch',
                                    work/'src/lib.rs'], work)
        found = re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)', log, re.M)
        line_numbers = [int(x) for x in re.findall(r'effects\.rs:(\d+):',log)]
        if (not status or not found or not any(n>len(prefix_source.splitlines()) for n in line_numbers)
                or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log)
                or re.search(r'error\[E|timed? ?out|rlimit|resource limit|internal error',log,re.I)):
            raise ValueError(f'missing proof rejection for {name}\n{log[-1500:]}')
        refused[name] = found[1]
    path.write_text(prefix_source + template + '\n}\n')
    return count, refused


def package(work, staged):
    manifest = (ROOT/'tee/boundary/Cargo.toml').read_text()
    needle = '../../.tools/verus-source/source/vstd'
    if manifest.count(needle) != 1:
        raise ValueError('unrecognized boundary dependency')
    (staged/'Cargo.toml').write_text(manifest.replace(needle,str(ROOT/'.tools/verus-source/source/vstd')))
    (work/'Cargo.toml').write_text(f'''[package]
name="measured-handshake-vectors"
version="0.1.0"
edition="2021"
[lib]
name="confined_tee"
path={json.dumps(str(ROOT/'tee/src/lib.rs'))}
[[bin]]
name="measured-handshake-vectors"
path={json.dumps(str(VECTORS))}
[dependencies]
confined-boundary={{path="boundary"}}
sha2="=0.10.9"
zeroize={{version="=1.8.2",features=["alloc"]}}
snow={{path={json.dumps(str(ROOT/'tee/vendor/snow'))},default-features=false,features=["default-resolver","use-chacha20poly1305","use-curve25519","use-sha2","use-getrandom"]}}
''')
    shutil.copyfile(ROOT/'tee/Cargo.lock',work/'Cargo.lock')


def registry(lock):
    return {(p['name'],p['version'],p['source'],p['checksum'])
            for p in tomllib.loads(lock.read_text())['package'] if 'source' in p}


def compiled(work, cargo):
    command = [cargo,'build','--offline','--release','--target-dir',work/'target','--bin','measured-handshake-vectors']
    status, log = base.checked(command,work)
    if status:
        raise ValueError('compiled integration failed\n'+log[-2400:])
    packages = registry(work/'Cargo.lock')
    if not packages or not packages <= registry(ROOT/'tee/Cargo.lock'):
        raise ValueError('dependency differs from the service lock')
    binary = work/'target/release/measured-handshake-vectors'
    result = subprocess.check_output([binary],cwd=work,text=True,timeout=120).strip()
    if result != '24 measured handshake sessions, 66500 application bytes delivered':
        raise ValueError('unexpected measured session coverage: ' + result)
    intro = ('use confined_boundary::{effects::{Io,measured_prelude::dummy_epoch::{Ready,answer}},'
             'noise_nk::Primitives};\n')
    controls = {
        'reuse': ('fn twice<C:Primitives,I:Io>(x:Ready<C>,io:&mut I){let _=answer(x,io,0);let _=answer(x,io,0);}', 'E0382'),
        'expose': ('fn raw<C:Primitives>(x:Ready<C>){let _=x.established;}', 'E0616'),
    }
    for label,(body,code) in controls.items():
        source = work/(label+'.rs')
        source.write_text(intro+body+'\nfn main() {}\n')
        name = 'reject-' + label
        with (work/'Cargo.toml').open('a') as manifest:
            manifest.write(f'\n[[bin]]\nname={json.dumps(name)}\npath={json.dumps(str(source))}\n')
        status, log = base.checked([cargo,'build','--release','--offline','--locked',
                                   '--target-dir',work/'target','--bin',name],work)
        if not status or f'error[{code}]' not in log:
            raise ValueError('unchecked external capability use: '+label)
    return {'sessions':24,'delivered_bytes':66500,'registry_packages':len(packages),
            'compiler_controls':{name:value[1] for name,value in controls.items()}}


def verify(verus, cargo, rustc, work):
    previous = json.loads(PRELUDE.read_bytes())
    sender = json.loads(SENDER.read_bytes())
    for rel, expected in sender['source']['inputs_sha256'].items():
        if base.sha(ROOT / rel) != expected:
            raise ValueError('different qualified sender input: ' + rel)
    for path in (prelude.TEMPLATE, prelude.VECTORS, prelude.SOURCE, Path(prelude.__file__)):
        if base.sha(path)!=previous['source_sha256'][path.name]:
            raise ValueError('different measured prelude input: '+path.name)
    for name,digest in previous['tools_sha256'].items():
        if base.sha(verus.parent/name)!=digest:
            raise ValueError('different measured prelude tool: '+name)
    if base.sha(rustc)!=previous['rustc_sha256']:
        raise ValueError('different measured prelude compiler')
    staged = work/'boundary'
    staged.mkdir()
    path, prefix_source, template, prefix = stage(staged)
    if prefix!=previous['production_prefix_sha256']:
        raise ValueError('different production handshake source')
    count, refused = verify_source(verus,staged,path,prefix_source,template)
    package(work,staged)
    host=compiled(work,cargo)
    inputs = [TEMPLATE,VECTORS,PRELUDE,SENDER,DUMMY,PACKETS/'check_dummy_game.py',Path(__file__),Path(base.__file__),
              ROOT/'tee/Cargo.toml',ROOT/'tee/Cargo.lock',ROOT/'tee/boundary/Cargo.toml',ROOT/'tee/vendor/snow/Cargo.toml',
              ROOT/'tee/vendor/snow/build.rs',*sorted((ROOT/'tee/vendor/snow/src').rglob('*.rs')),
              *sorted(base.BOUNDARY.glob('*.rs')),*sorted((ROOT/'tee/src').rglob('*.rs'))]
    return {'inputs_sha256':{str(p.relative_to(ROOT)):base.sha(p) for p in inputs},
            'production_prefix_sha256':prefix,'strict_boundary_with_candidate_and_sender':count,
            'semantic_controls':refused,'host_vectors':host,'issuer':'local marker returning its calculated binding',
            'nitro_hardware':False,'whole_application_proved':False}


if __name__ == '__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=ROOT/'.tools/verus/verus-x86-linux/verus')
    parser.add_argument('--cargo',default='cargo')
    parser.add_argument('--rustc',type=Path)
    args=parser.parse_args()
    rustc=args.rustc or Path(subprocess.check_output(['rustup','which','rustc'],text=True).strip())
    with tempfile.TemporaryDirectory() as tmp:
        result=verify(args.verus.resolve(),args.cargo,rustc.resolve(),Path(tmp))
    print(json.dumps(result,indent=2))
