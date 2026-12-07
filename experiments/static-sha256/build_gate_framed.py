#!/usr/bin/env python3
"""Bind the framed ARM64 load image to the later clean software-gate source."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys

import framed_layout
from check_service_profile import FRAMED_SHA256, headers
from rebuild_selected import HERE, ROOT, TARGET, checkout, digest, output, selected

REVISION = '0d33403950e28ae3594b7d7245b51ff8e6f9dac6'
TREE = '300a80f92d7283afb69c23c66a9d20cdb7449c6a'
CARGO_ELF = 'f1f58b7de6906f9a2657fec311a76db153d87113b55a01c833f016eb49f722d7'
FRAMED_LOADS = [
    (0x200000, 4, 9393792, 9393792, 'ae3a583d9c877f20109863e8e17bc79845ac5e39758138ee5ba8d76046a5e384'),
    (0xb05680, 5, 615864, 615864, '3dbc2ee20ae6879c787a45dbeb5f3946a98adcdf055f691c6fcaf33742ca0a56'),
    (0xbabc38, 6, 20328, 21448, '8677daa46df87eafcf85bb4fc8cc1de397f37d6bdd6ff73078a4f08cb00584b3'),
    (0xbc0ba0, 6, 2944, 9289, '9baa0cfdbaed6ea9aac152412a5f203ba46d645658cbb0323f5d16bf2159adf8'),
]


def loads(raw):
    return [(vaddr, flags, length, memory, hashlib.sha256(raw[offset:offset+length]).hexdigest())
            for typ, flags, offset, vaddr, _, length, memory, _ in headers(raw) if typ == 1]


def link():
    """Build both layouts from the same fresh linker arguments and input objects."""
    work = Path(os.environ['ZDR_LAYOUT_WORK'])
    linker = os.environ['ZDR_LAYOUT_LINKER']
    args = sys.argv[1:]
    dest = Path(args[args.index('-o')+1])
    layout = work / 'layout.ld'
    link_map = work / 'default.map'
    subprocess.run([linker, *args, '--Map='+str(link_map)], check=True)
    if digest(dest) != CARGO_ELF:
        raise ValueError('first ARM64 link differs from the recorded gate-source executable')
    layout.write_text(framed_layout.text_layout(link_map.read_text()))
    linked = work / 'framed-code.elf'
    restored = work / 'framed-load-image.elf'
    subprocess.run([linker, *args, '-T', layout, '-o', linked], check=True)
    raw = framed_layout.order_unwind(linked.read_bytes())
    if loads(raw) != FRAMED_LOADS:
        raise ValueError('framed load segments, addresses, permissions or memory sizes differ')
    restored.write_bytes(raw)


def negative_controls(work):
    link_map = (work/'default.map').read_text()
    linked = (work/'framed-code.elf').read_bytes()
    sec, rows = framed_layout.unwind_rows(linked)
    changed = bytearray(linked)
    first = min(rows)
    offset = sec['.eh_frame'][1] + rows[first][0]
    struct.pack_into('<I', changed, offset+12, framed_layout.FUNCTIONS[first]-4)
    checks = [('missing_offer_function', framed_layout.text_layout, link_map.replace(framed_layout.OFFER, 'other')),
              ('short_unwind_extent', framed_layout.order_unwind, changed)]
    rejected = {}
    for name, action, value in checks:
        try:
            action(value)
        except ValueError as error:
            rejected[name] = str(error)
        else:
            raise ValueError('control was accepted: '+name)
    code = bytearray((work/'framed-load-image.elf').read_bytes())
    code[sec['.text'][1]] ^= 1
    if loads(code) == FRAMED_LOADS:
        raise ValueError('changed executable word retained the expected load digest')
    rejected['changed_text_byte'] = 'different executable segment digest'
    return rejected


def verify(work):
    selected('framed')
    work.mkdir()
    source = work/'source'
    if checkout(REVISION, source) != TREE:
        raise ValueError('different gate source or patch')
    (source/'.tools').symlink_to(ROOT/'.tools', target_is_directory=True)
    # rustc selects direct GNU LLD arguments from this linker basename.
    wrapper = work/'rust-lld'
    wrapper.symlink_to(Path(__file__).resolve())
    rust = output('rustc','-vV')
    host, = [line[6:] for line in rust.splitlines() if line.startswith('host: ')]
    sysroot = Path(output('rustc','--print','sysroot'))
    bindir = sysroot/'lib/rustlib'/host/'bin'
    env = os.environ | {'ZDR_LAYOUT_WORK': str(work), 'ZDR_LAYOUT_LINKER': str(bindir/'rust-lld'),
                        'ZDR_PROFILE_SOURCE': str(source), 'RUSTC_WRAPPER': str(HERE/'profile_rustc.py'),
                        'CARGO_TARGET_DIR': str(work/'target'),
                        'CC_aarch64_unknown_linux_musl': os.environ.get('CC_aarch64_unknown_linux_musl','clang'),
                        'CARGO_TARGET_AARCH64_UNKNOWN_LINUX_MUSL_LINKER': str(wrapper)}
    cmd = ['cargo','build','--offline','--locked','--release','--manifest-path','tee/Cargo.toml',
           '--target',TARGET,'-p','confined-nitro','--no-default-features','--features','service','--bin','nitro-service']
    with (work/'build.log').open('wb') as log:
        proc = subprocess.run(cmd, cwd=source, env=env, stdout=log, stderr=subprocess.STDOUT)
    if proc.returncode:
        raise ValueError('gate-source compilation or link failed, see '+str(work/'build.log'))
    subprocess.run(['git','diff-files','--quiet','--'],cwd=source,check=True)
    raw = work/'framed-load-image.elf'
    stripped = work/'framed-stripped.elf'
    tools_env = env | {'LD_LIBRARY_PATH': str(sysroot/'lib')+':'+os.environ.get('LD_LIBRARY_PATH','')}
    subprocess.run([bindir/'rust-objcopy','--strip-all',raw,stripped],env=tools_env,check=True)
    if digest(stripped) != FRAMED_SHA256:
        raise ValueError('complete stripped image differs from the framed proof artifact')
    inputs = [Path(__file__), Path(framed_layout.__file__), HERE/'rebuild_selected.py', HERE/'check_service_profile.py',
              HERE/'candidate.patch', HERE/'profile_rustc.py', HERE/'service-profile.json', HERE/'framing-profile-evidence.json',
              ROOT/'assurance/evidence/linux-software-gate-0d33403.json']
    result = {'revision': REVISION,'patched_tree': TREE,'cargo_command': cmd,'rustc': rust.splitlines(),
              'tools_sha256': {name:digest(bindir/name) for name in ('rust-lld','rust-objcopy')},
              'compiler':output(env['CC_aarch64_unknown_linux_musl'],'--version').splitlines(),
              'inputs_sha256': {str(p.resolve().relative_to(ROOT)):digest(p) for p in inputs},
              'source_inputs_sha256': {'tee/Cargo.lock':digest(source/'tee/Cargo.lock')},
              'initial_link_sha256': CARGO_ELF, 'relinked_sha256': digest(work/'framed-code.elf'),
              'load_image_sha256': digest(raw), 'framed_stripped_sha256': digest(stripped), 'stripped_bytes':stripped.stat().st_size,
              'load_segments':FRAMED_LOADS,'fde_covered_ranges':sorted(framed_layout.FUNCTIONS.items()),
              'build_log_sha256':digest(work/'build.log'),'layout_script_sha256':digest(work/'layout.ld'),
              'controls':negative_controls(work),'operator_approved':False,'whole_application_proved':False}
    (work/'binding.json').write_text(json.dumps(result,indent=2)+'\n')
    return result


if __name__ == '__main__':
    if Path(sys.argv[0]).name == 'rust-lld':
        link()
    else:
        parser = argparse.ArgumentParser(description=__doc__)
        parser.add_argument('work',type=Path,help='new build directory')
        args = parser.parse_args()
        print(json.dumps(verify(args.work.resolve()),indent=2))
