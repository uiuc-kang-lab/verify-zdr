"""Replay the two selected native images, PID1 and the strict custody article."""
import argparse
import json
from pathlib import Path
import re
import subprocess
import tempfile

from native import cut_checks, digest, load_bytes

HERE = Path(__file__).resolve().parent
PARENTS = (
    'proof/machine/lifecycle/receipt.json',
    'proof/nitro-bootstrap-no-restart/evidence.json',
    'proof/eif-bootstrap-identity/evidence.json',
    'proof/interleaved-epoch-custody/evidence.json',
    'proof/retired-byte-custody/evidence.json',
)
CONTROLS = {
    'outer_wait_certifies_worker': ('Control { outer: Outer::OriginalReaped, ..c }',
                                  'Control { outer: Outer::OriginalReaped, inner: Inner::Reaped, ..c }'),
    'request_retires_alias': ('Row { revoking: r.revoking.insert(p), ..r }',
                              'Row { revoking: r.revoking.insert(p), live: r.live.remove(p), ..r }'),
    'omit_destination_pin': ('t.src == k || t.dst == k', 't.src == k'),
    'discard_late_write': ('r.dirty || t.dst == k', 'r.dirty'),
    'release_with_accepted_dma': ('c.frozen && r.held && drained(r) && !r.dirty',
                                  'c.frozen && r.held && r.live.is_empty() && !r.dirty'),
}
THEOREMS = ['one_step','prefixes','paired_ticket','permanently_released','two_parent_cuts',
            'actual_reap_history','protected_pause','ineffective_stop','delayed_transfer_witness',
            'pending_blocks_disposition','one_alias_ack_is_local']


def verify(verus):
    version = Path(verus).resolve().parent
    tools = {k:digest((version / k).read_bytes()) for k in ('verus','rust_verify','z3','vstd.vir')}
    flags = [verus, '--no-cheating', '--num-threads','1','--triggers-mode','silent']
    src = (HERE/'custody.rs').read_text()
    assert re.findall(r'^proof fn (\w+)',src,re.M) == THEOREMS
    with tempfile.TemporaryDirectory() as out:
        def run(source):
            p = Path(out)/'custody.rs'
            p.write_text(source)
            r = subprocess.run([*flags,str(p)], cwd=out, capture_output=True, text=True, timeout=120)
            return r.returncode, r.stdout+r.stderr
        status, output = run(src)
        if status or f'{len(THEOREMS)} verified, 0 errors' not in output:
            raise RuntimeError(output)
        for name,(before,after) in CONTROLS.items():
            assert src.count(before) == 1
            status, output = run(src.replace(before,after))
            if status == 0 or not re.search(r'(postcondition not satisfied|assertion failed|precondition not satisfied)',output):
                raise RuntimeError((name,output))
    return tools


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for key in ('sources','original','framed','init','verus'):
        ap.add_argument('--'+key, required=True, type=Path)
    args = ap.parse_args()
    parents = {p:(args.sources / p).read_bytes() for p in PARENTS}
    lifecycle, pid1, eif, interleaved, retired = [json.loads(parents[p]) for p in PARENTS]
    sources = {p:digest((args.sources/p).read_bytes()) for p in lifecycle['sources']}
    assert sources == lifecycle['sources']
    controller = lifecycle['each_image']['symbols']['controller']
    assert (controller['pc'],controller['size']) == ('0xb0be7c',388)
    assert {'wait_for_original_pid','returned_to_saved_main_caller','retain_exact_kernel_child_pid'}.issubset(pid1['symbolic_arm_obligations'])
    assert pid1['scope']['max_pid1_fork_calls'] == 1 and pid1['scope']['ordinary_cmd'] == '/service'
    spans = []
    images = {}
    for name in ('original','framed'):
        data = getattr(args,name).read_bytes()
        images[name] = digest(data)
        assert images[name] == lifecycle['elf_sha256'][name] == pid1['service_sha256'][name]
        for predecessor in (interleaved, retired):
            assert images[name] == predecessor['profiles'][name]['service_sha256']
        spans.append(load_bytes(data,0xb0be7c,388))
        assert digest(spans[-1]) == controller['sha256']
    init = args.init.read_bytes()
    assert digest(init) == pid1['init']['sha256'] == eif['components']['init']['sha256']
    init_span = load_bytes(init,0x4106d4,104)
    fixture = cut_checks(spans,init_span)
    tools = verify(str(args.verus))
    assert tools == pid1['verus_tools_sha256'] == retired['tools_sha256']
    print(json.dumps({
        'schema':'stopped-enclave-epoch-custody/v1', 'service_sha256':images,
        'init_sha256':digest(init), 'sources_sha256':sources,
        'parents_sha256':{p:digest(data) for p,data in parents.items()},
        'article_sha256':{f:digest((HERE/f).read_bytes()) for f in ('custody.rs','native.py','check.py')},
        'tools_sha256':tools, 'strict_theorems':THEOREMS, 'semantic_controls':list(CONTROLS),
        'native':{'controller':[0xb0be7c,388,controller['sha256']],
                  'pid1_wait':[0x4106d4,104,digest(init_span)],
                  'fixture':fixture,'branch_controls':['invert_inner_pid_equality','invert_outer_pid_equality']},
        'scope':{'service_cut':'exact original worker reaped by service supervisor under A-WAIT',
                 'outer_cut':'original service reaped by PID1; worker status independent',
                 'source_and_destination_pins':True,'outstanding_aliases_require_acknowledgment':True,
                 'platform_freeze_separate_from_stop':True,'all_copy_inventory_external':True,
                 'platform_disposition_external':True,'arbitrary_interruption_prefixes':True,
                 'eventual_disposition_required':False,'deployment_population_verified':False},
    },sort_keys=True,indent=2))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('run without -O')
    main()
