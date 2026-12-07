"""Recheck the selected kernel cuts, the joined Verus article and semantic controls."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import tempfile

from native import BARRIERS, CALL, GATE, STORE, TAIL, check, execute

HERE = Path(__file__).resolve().parent
PARENTS = ('guest-worker-context-switch','retired-frame-translations','stopped-enclave-epoch-custody','eif-bootstrap-identity')
CHANGES = {
    'clear_counted_as_complete': ('Scan::Tail(t.invocation,0) } else', 'Scan::Completed } else'),
    'tlbi_issue_counted_as_complete': ('k+1==tail().len()', 'k+1==7'),
    'prior_rollover_accepted': ('t.cycle==cycle && t.invocation==id', 't.invocation==id'),
    'different_invocation_accepted': ('t.cycle==cycle && t.invocation==id', 't.cycle==cycle'),
    'discard_old_bit': ('t.cycle==cycle && success && old', 't.cycle==cycle && success'),
    'credit_cpu_zero_for_all': ('=> tr::step(b.mm,tr::Event::InvalidateLocal(i))', '=> tr::step(b.mm,tr::Event::InvalidateLocal(0))'),
}
NEW = ['actual_sequence','interrupted_last_cpu','finish_cut','one_native_step','every_cut','widen',
       'part_history','completed_provenance','all_prior_instructions','no_retained_cpu_translation','cpu_ack_to_custody']


def digest(data):
    return hashlib.sha256(data).hexdigest()


def strict(verus,work,source,model):
    file = work/'combined.rs'
    file.write_text(source + '\n' + model)
    res = subprocess.run([verus,'--no-cheating','--num-threads','1','--triggers-mode','silent',file],
                         cwd=work,capture_output=True,text=True,timeout=120)
    return res.returncode,res.stdout+res.stderr


def verify(verus,source,translation):
    model = (HERE/'completed.rs').read_text()
    assert re.findall(r'^proof fn (\w+)',model,re.M) == NEW
    spec = re.search(r'spec fn tail\(\) -> Seq<nat> \{\s*seq!\[([^\]]+)\]',model)[1]
    assert [int(x.removesuffix('nat'),16) for x in spec.split(',')] == TAIL
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        (work/'translations.rs').write_text(translation)
        code,log = strict(verus,work,source,model)
        if code or '34 verified, 0 errors' not in log:
            raise ValueError(log[-4000:])
        for name,(old,new) in CHANGES.items():
            assert model.count(old)==1
            code,log=strict(verus,work,source,model.replace(old,new))
            if not code or not re.search('postcondition not satisfied|assertion failed|precondition not satisfied',log):
                raise ValueError((name,log[-1800:]))


def main():
    cli=argparse.ArgumentParser(description=__doc__)
    for name in ('sources','kernel','original','framed','verus'):
        cli.add_argument('--'+name,type=Path,required=True)
    args=cli.parse_args()
    paths=[f'proof/{x}/evidence.json' for x in PARENTS]
    data={p:(args.sources/p).read_bytes() for p in paths}
    sw,tlb,epoch,eif=[json.loads(data[p]) for p in paths]
    images={k:digest(getattr(args,k).read_bytes()) for k in ('original','framed')}
    assert images==epoch['service_sha256']=={k:v['service_sha256'] for k,v in sw['profiles'].items()}
    kernel=args.kernel.read_bytes()
    assert digest(kernel)==sw['kernel_sha256']==tlb['kernel_sha256']==eif['components']['kernel']['sha256']
    assert epoch['init_sha256']==eif['components']['init']['sha256']
    assert sw['control']['test_and_clear_call']==hex(CALL) and sw['control']['local_vmalle1']==hex(BARRIERS[1][0])
    assert sw['control']['possible_cpu_limit']==128 and sw['scope']['pending_cpu_local_vmalle1_before_incoming_ttbr']
    facts=check(kernel)
    changed=bytearray(kernel)
    struct.pack_into('<I',changed,0x1c2e8,0xd503201f)
    assert execute(changed,64,[0,1],0)[3]!=BARRIERS
    changed=bytearray(kernel)
    struct.pack_into('<I',changed,GATE,0x350000e0)
    assert execute(changed,64,[0,0],0)[3]==BARRIERS
    originals={}
    for path,prev in [('proof/retired-frame-translations/translations.rs',tlb),('proof/stopped-enclave-epoch-custody/custody.rs',epoch)]:
        b=(args.sources/path).read_bytes()
        assert digest(b)==prev['article_sha256'][Path(path).name]
        originals[path]=b
    tools={k:digest((args.verus.resolve().parent/k).read_bytes()) for k in ('verus','rust_verify','vstd.vir','z3')}
    assert tools==tlb['tools_sha256']==epoch['tools_sha256']
    trans,prev=[v.decode() for v in originals.values()]
    verify(args.verus,prev,trans)
    print(json.dumps({'schema':'completed-cpu-epoch-invalidation/v1','kernel_sha256':digest(kernel),
        'service_sha256':images,'init_sha256':epoch['init_sha256'],'parents_sha256':{p:digest(b) for p,b in data.items()},
        'parent_modules_sha256':{p:digest(b) for p,b in originals.items()},
        'article_sha256':{p:digest((HERE/p).read_bytes()) for p in ('native.py','completed.rs','check.py')},
        'tools_sha256':tools,'native':facts,'strict_verified':34,'new_theorems':NEW,
        'semantic_controls':list(CHANGES),'native_controls':['omit_vmalle1','invert_old_bit_gate'],
        'scope':{'per_cpu_same_rollover_invocation':True,'must_retire_final_isb':True,'cpu_alias_only':True,
                 'pending_dma_preserved':True,'all_eligible_cpus_required':True,'no_refill_required':True,
                 'complete_deployment_cpu_roster_observed':False,'remote_tlbi_instruction':False,
                 'hardware_tlb_effect_assumed':True,'full_platform_disposition':False}},indent=2,sort_keys=True))


if __name__=='__main__':
    if not __debug__: raise RuntimeError('run without -O')
    main()
