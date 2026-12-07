"""Check the finite translation model and its selected guest-kernel premises."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
PTE = 'proof/guest-worker-present-pte/evidence.json'
SWITCH = 'proof/guest-worker-context-switch/evidence.json'
PARENTS = {PTE: '8404c15f4dec467b0a7b577015cb83a7966d23de79b0a3cdd6b246832647c68d',
           SWITCH: '58b22bba4a3c14d88e4e66f2242b10b62ae0198a19a536e89d44efb38a5af6d9'}
CONTROLS = {'allow_old_asid_without_local_invalidation': ('eligible(m, i) && (a == r.old_asid ==> '
                                               'm.cpus[i].invalidated)',
                                               'eligible(m, i)'),
 'drop_effect_of_local_invalidation': ('update(m, i, Cpu { tlb: Set::empty(), invalidated: true',
                                       'update(m, i, Cpu { tlb: m.cpus[i].tlb, invalidated: true'),
 'allow_late_alias': ('r.pages.contains(p) ==> v.frame != r.frame,', 'true,'),
 'allow_global_stale_entry': ('e.asid == Some(r.old_asid) && !c.invalidated', '!c.invalidated'),
 'give_credit_for_other_cpu_flush': ('#[trigger] xs[i] == Event::InvalidateLocal(cpu)',
                                     '(#[trigger] xs[i] == Event::InvalidateLocal(cpu) || xs[i] == '
                                     'Event::InvalidateLocal(cpu+1))')}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def checked(verus, file, directory):
    flags = ['--no-cheating','--edition','2021','--num-threads','1','--rlimit','30','--triggers-mode','silent']
    return subprocess.run([verus, *flags, file], cwd=directory, text=True,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT)


def evidence(root, verus):
    for file, pin in PARENTS.items():
        if sha(root/file) != pin:
            raise ValueError('different kernel proof at '+file)
    pte, switch = (json.loads((root/file).read_bytes()) for file in (PTE, SWITCH))
    if (switch['parents_sha256'].get(PTE) != PARENTS[PTE] or switch['kernel_sha256'] != pte['kernel_sha256']
            or not pte['scope']['present_pte_cleared'] or not switch['scope']['pending_cpu_local_vmalle1_before_incoming_ttbr']
            or pte['scope']['all_aliases_revoked'] or switch['scope']['remote_tlb_invalidation_proved']):
        raise ValueError('different PTE or local ASID scope')
    source = HERE/'translations.rs'
    text = source.read_text()
    with tempfile.TemporaryDirectory(prefix='retired-translation-') as tmp:
        directory = Path(tmp)
        positive = checked(verus, source, directory)
        result = re.search(r'verification results:: (\d+) verified, 0 errors', positive.stdout)
        if positive.returncode or not result or int(result[1]) < 10:
            raise ValueError('translation proof failed\n'+positive.stdout)
        for name, (before, after) in CONTROLS.items():
            if text.count(before) != 1:
                raise ValueError('stale mutation '+name)
            mutant = directory/'mutant.rs'
            mutant.write_text(text.replace(before, after))
            negative = checked(verus, mutant, directory)
            if (not negative.returncode or 'verification results::' not in negative.stdout or
                    not any(reason in negative.stdout for reason in ('assertion failed','precondition not satisfied',
                                                                     'postcondition not satisfied')) or
                    'resource limit' in negative.stdout):
                raise ValueError('unrelated mutation result: '+name+'\n'+negative.stdout)
    return {'schema':'retired-frame-translations-v1','parents_sha256':PARENTS,'kernel_sha256':pte['kernel_sha256'],
            'article_sha256':{p:sha(HERE/p) for p in ('translations.rs','check.py')},
            'tools_sha256':{p:sha(verus.parent/p) for p in ('verus','rust_verify','vstd.vir','z3')},
            'verified':int(result[1]),'negative_controls':list(CONTROLS),
            'scope':{'theorem':'all_cpus_after_stop','regime':'one VMID and stage-1 EL0/EL1 translation regime',
                     'arbitrary_cpu_interleaving':True,'arbitrary_stop':True,'per_cpu_local_invalidation_credit':True,
                     'requires_post_clear_table_coverage':True,'requires_no_stale_global_or_other_asid_alias':True,
                     'requires_no_stale_refill_after_barriers':True,'requires_hardware_translation_semantics':True,
                     'physical_erasure':False,'deployment_safe_reassignment':False}}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources',type=Path,default=HERE.parents[1])
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    parser.add_argument('--check',action='store_true')
    args = parser.parse_args()
    if not args.verus:
        parser.error('supply the pinned verifier with --verus or ZDR_VERUS')
    data = json.dumps(evidence(args.sources.resolve(), args.verus.resolve()),indent=2,sort_keys=True)+'\n'
    target = HERE/'evidence.json'
    if args.check:
        if target.read_text() != data:
            raise ValueError('different translation proof receipt')
    else:
        target.write_text(data)


if __name__ == '__main__':
    main()
