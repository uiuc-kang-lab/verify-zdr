#!/usr/bin/env python3
"""Rebuild the complete selected ARM64 service without an existing reference ELF."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess


HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
TARGET = 'aarch64-unknown-linux-musl'
BINARY = Path('target') / TARGET / 'release/nitro-service'
BASE = HERE/'service-profile-evidence.json'
FRAMED = HERE/'framing-profile-evidence.json'


def digest(path):
    with path.open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def output(*cmd, cwd=None):
    return subprocess.check_output(cmd, cwd=cwd, text=True).strip()


def selected(name):
    base = json.loads(BASE.read_bytes())
    for filename in ('candidate.patch', 'profile_rustc.py', 'service-profile.json'):
        if digest(HERE/filename) != base['input_sha256'][filename]:
            raise ValueError('changed proof build input: ' + filename)
    if name == 'original':
        return base['reference_source'], base['reference_linked_sha256'], None
    framed = json.loads(FRAMED.read_bytes())
    if framed['reference_linked_sha256'] != base['reference_linked_sha256']:
        raise ValueError('framing record selects another original image')
    return framed['source_revision'], framed['candidate_linked_sha256'], framed['patched_source_tree']


def checkout(revision, source):
    source.mkdir()
    with subprocess.Popen(['git','-C',ROOT,'archive',revision], stdout=subprocess.PIPE) as archive:
        subprocess.run(['tar','-x','-C',source], stdin=archive.stdout, check=True)
        archive.stdout.close()
        if archive.wait():
            raise ValueError('could not archive proof source revision')
    subprocess.run(['git','init','-q'], cwd=source, check=True)
    subprocess.run(['git','apply',HERE/'candidate.patch'], cwd=source, check=True)
    subprocess.run(['git','add','--force','--','.'], cwd=source, check=True)
    return output('git','write-tree',cwd=source)


def build(name, work):
    revision, expected, expected_tree = selected(name)
    work.mkdir()
    source = work/'source'
    tree = checkout(revision,source)
    if expected_tree is not None and tree != expected_tree:
        raise ValueError('reconstructed patched source differs from the framing build')
    (source/'.tools').symlink_to(ROOT/'.tools',target_is_directory=True)
    rust = output('rustc','-vV').splitlines()
    host, = [line.removeprefix('host: ') for line in rust if line.startswith('host: ')]
    sysroot = Path(output('rustc','--print','sysroot'))
    linker = sysroot/'lib/rustlib'/host/'bin/rust-lld'
    cc = os.environ.get('CC_aarch64_unknown_linux_musl','clang')
    cc_version = output(cc,'--version').splitlines()
    env = os.environ | {'CARGO_TARGET_DIR':str(work/'target'), 'CC_aarch64_unknown_linux_musl':cc,
                        'CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER':str(linker),
                        'RUSTC_WRAPPER':str(HERE/'profile_rustc.py'), 'ZDR_PROFILE_SOURCE':str(source)}
    command = ['cargo','build','--manifest-path','tee/Cargo.toml','--offline','--locked','--release','--target',
               TARGET,'-p','confined-nitro','--no-default-features','--features','service','--bin','nitro-service']
    log = work/'build.log'
    with log.open('wb') as stream:
        proc = subprocess.run(command,cwd=source,env=env,stdout=stream,stderr=subprocess.STDOUT)
    if proc.returncode:
        raise ValueError(f'service build failed, see {log}')
    subprocess.run(['git','diff-files','--quiet','--'],cwd=source,check=True)
    elf = work/BINARY
    measured = digest(elf)
    if measured != expected:
        raise ValueError(f'complete {name} ELF differs: observed {measured}, expected {expected}')
    inputs = [BASE,FRAMED,HERE/'candidate.patch',HERE/'profile_rustc.py',HERE/'service-profile.json',
              Path(__file__).resolve()]
    receipt = {'profile':name,'source_revision':revision,'patched_source_tree':tree,
               'host':{'os':platform.system(),'machine':platform.machine()},'command':command,
               'tools':{'rustc':rust,'cargo':output('cargo','-V'),'cc':cc_version,'linker_sha256':digest(linker)},
               'inputs_sha256':{str(p.relative_to(ROOT)):digest(p) for p in inputs},
               'cargo_lock_sha256':digest(source/'tee/Cargo.lock'),'build_log_sha256':digest(log),
               'artifact':{'path':str(BINARY),'bytes':elf.stat().st_size,'sha256':measured},
               'operator_approved':False,'nitro_hardware':False}
    (work/'artifact-receipt.json').write_text(json.dumps(receipt,indent=2)+'\n')
    return receipt


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('profile',choices=('original','framed'))
    parser.add_argument('work',type=Path,help='new build directory')
    args = parser.parse_args()
    try:
        receipt = build(args.profile,args.work.resolve())
    except (OSError,ValueError,subprocess.SubprocessError) as error:
        parser.exit(1, str(error)+'\n')
    print(json.dumps(receipt,indent=2))
