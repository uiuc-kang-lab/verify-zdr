#!/usr/bin/env python3
"""Rebuild the PID1 supervision receipt from the original static public ELF."""
import argparse
from copy import deepcopy
import hashlib
from importlib.metadata import version
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

import capstone
import triton
from controls import arm_controls
from image import (BLOB, BUILD, END, EXEC, FORK, MAIN, REBOOT, SHA, UPSTREAM, WAIT,
                   Image, check_literals, fork_wrapper, graph_source, main_graph,
                   path_contracts, require)
from machine import path_shapes, symbolic
from selection import select_supervision

HERE = Path(__file__).resolve().parent
PARENT = 'proof/machine/lifecycle/receipt.json'
PARENT_SHA = 'eda0e21ed91290c9bc506e1e89fa58273541ac0bb395fff8f152aa1045c7a3da'


def digest(path):
    with Path(path).open('rb') as f:
        return hashlib.file_digest(f, 'sha256').hexdigest()


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def command(args, cwd):
    return subprocess.run(args, cwd=cwd, text=True, stdout=subprocess.PIPE,
                          stderr=subprocess.STDOUT, check=False)


def verify(verus, graph, work):
    flags = [verus, '--edition', '2021', '--num-threads', '1', '--triggers-mode', 'silent',
             '--no-cheating', '--rlimit', '60']
    article = (HERE / 'supervision.rs').read_text()
    predicates = [('post_fork_phase', FORK+4, 1), ('parent_phase', 0x4106e8, 2),
                  ('child_phase', 0x41073c, 4), ('post_reboot_phase', REBOOT+4, 8)]
    # The host fixture calls only the verified adjacency-table certifier.
    # No input bytes from the ARM64 artifact are executable on this host route.
    checks = [f'assert!(g[{(pc-MAIN)//4}].phases & {mask} != 0);' for _,pc,mask in predicates]
    host = '\nfn main() {\nlet mut g = graph();\nassert!(certify(&g));\n' + '\n'.join(checks)
    host += f'\ng[{(REBOOT+4-MAIN)//4}].out = vec![{(FORK-MAIN)//4}];\n'
    host += 'assert!(!certify(&g));\nprintln!("checked actual control graph");\n}\n'
    entry = work/'supervised.rs'
    entry.write_text(article+'\n'+graph+host)
    exe = work/'supervised'
    p = command([*flags, '--compile', entry, '-o', exe], work)
    require(p.returncode == 0, p.stdout)
    count = re.search(r'verification results:: (\d+) verified, 0 errors', p.stdout)
    require(count and int(count[1]) >= 6, 'missing strict positive obligations')
    run = command([exe], work)
    require(run.returncode == 0 and run.stdout.strip() == 'checked actual control graph', run.stdout)
    tests = [
        ('omit_propagation_check', 'm & g[d].phases!=m', 'false', 'certify'),
        ('remove_trace_premise', 'requires valid(g),walk(g,p),0<=i<j<p.len(),',
         'requires valid(g),0<=i<j<p.len(),', 'one_fork'),
    ]
    rejected = {}
    for name, before, after, function in tests:
        require(article.count(before)==1, 'stale proof control '+name)
        file = work/'mutant.rs'
        file.write_text(article.replace(before, after))
        p = command([*flags, '--crate-type', 'lib', file], work)
        diagnostics = ('assertion failed', 'postcondition not satisfied', 'invariant not satisfied')
        found = next((diagnostic for diagnostic in diagnostics if diagnostic in p.stdout), None)
        require(p.returncode != 0 and found and 'resource limit' not in p.stdout,
                'unrelated formal control result '+name+'\n'+p.stdout)
        rejected[name] = {'theorem':function, 'diagnostic':found}
    return int(count[1]), rejected, sha(entry.read_text())


def selection_tests(receipt, lifecycle):
    wrong = '0'*64
    for name, service in lifecycle['elf_sha256'].items():
        actual = select_supervision(name, service, receipt, lifecycle, PARENT_SHA, 'unsealed')
        require(actual['linux_reboot_command'] == 19088743 and actual['physical_disposal'] is None,
                'incorrect public supervision projection')
        opposite = next(v for v in lifecycle['elf_sha256'].values() if v != service)
        trials = [(name, opposite, receipt)]
        for field, val in [('reboot_command',0x4321fedc),('max_pid1_fork_calls',2),
                           ('physical_disposal',True)]:
            other = deepcopy(receipt)
            other['scope'][field] = val
            trials.append((name, service, other))
        other = deepcopy(receipt)
        other['init']['sha256'] = wrong
        trials.append((name, service, other))
        for lane, elf, item in trials:
            try:
                select_supervision(lane, elf, item, lifecycle, PARENT_SHA, 'unsealed')
            except ValueError:
                continue
            raise ValueError('qualified a different profile, init, command, fork budget or disposal scope')
    return {'profiles':sorted(lifecycle['elf_sha256']), 'negative_cases_each':5}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('elf', type=Path)
    ap.add_argument('--sources', type=Path, default=HERE.parents[1])
    ap.add_argument('--verus', type=Path, default=os.environ.get('ZDR_VERUS'))
    ap.add_argument('--check', action='store_true')
    ap.add_argument('--output', type=Path, default=HERE/'evidence.json')
    a = ap.parse_args()
    require(a.verus and a.verus.is_file(), 'provide --verus or ZDR_VERUS')
    require(digest(a.sources/PARENT) == PARENT_SHA, 'incorrect lifecycle predecessor')
    lifecycle = json.loads((a.sources/PARENT).read_bytes())
    elf = Image(a.elf)
    graph, phases = main_graph(elf)
    source = graph_source(graph, phases)
    with tempfile.TemporaryDirectory() as d:
        obligations, proof_negatives, staged = verify(a.verus.resolve(), source, Path(d))
    pytools = {'capstone':capstone._cs._name, 'triton':triton.__file__}
    tools = {n:digest(a.verus.resolve().parent/n) for n in ('verus', 'rust_verify', 'vstd.vir', 'z3')}
    inputs = [p for p in HERE.iterdir() if p.suffix in ('.py','.rs')]
    tally = symbolic(elf)
    receipt = {
        'schema':'nitro-bootstrap-supervision-v1',
        'init':{'sha256':SHA, 'git_blob':BLOB, 'upstream_commit':UPSTREAM,
                'build_id':BUILD, 'bytes':len(elf.data), 'entry':'0x410980'},
        'scope':{'ordinary_cmd':'/service', 'max_pid1_fork_calls':1,
                 'max_clone_per_ordinary_libc_fork':1, 'wait_any_child':True,
                 'waits_for_original_pid':True, 'negative_wait_is_fatal':True,
                 'reboot_command':19088743, 'reboot_return_main_status':0,
                 'kernel_restart_outcome':None, 'physical_disposal':None,
                 'measurement_performed_by_article':False},
        'parents_sha256':{PARENT:PARENT_SHA}, 'service_sha256':lifecycle['elf_sha256'],
        'graph':{'start':hex(MAIN), 'end_exclusive':hex(END), 'nodes':len(graph),
                 'edges':sum(len(outs) for outs,_ in graph.values()),
                 'fork_wait_exec_reboot_pcs':list(map(hex,(FORK,WAIT,EXEC,REBOOT))),
                 'post_fork_parent_child_return_mask_sizes':list(map(len,phases)),
                 'generated_graph_sha256':sha(source), 'staged_verus_sha256':staged,
                 'libc_fork_alternative_calls_to_clone_helper':fork_wrapper(elf)},
        'cuts':path_contracts(elf,graph), 'literal_checks':check_literals(elf),
        'symbolic_arm_obligations':tally, 'exec_examples':path_shapes(elf),
        'strict_verified':obligations, 'binary_semantic_controls':arm_controls(elf),
        'verus_semantic_controls':proof_negatives,
        'source_sha256':{f.name:digest(f) for f in inputs}, 'verus_tools_sha256':tools,
        'aarch64_tools':{k:{'version':version('triton-library' if k=='triton' else k),
                           'native_library_sha256':digest(v)} for k,v in pytools.items()}}
    receipt['selector_checks'] = selection_tests(receipt,lifecycle)
    output = json.dumps(receipt,sort_keys=True,indent=2)+'\n'
    if a.check:
        require(a.output.read_text()==output, 'canonical receipt differs')
    else:
        a.output.write_text(output)
    print(f'{len(graph)} main nodes, {len(tally)} ARM equalities, {obligations} strict, '
          f'{len(receipt["binary_semantic_controls"])} ARM controls, {len(proof_negatives)} proof controls; {sha(output)}')


if __name__ == '__main__':
    main()
