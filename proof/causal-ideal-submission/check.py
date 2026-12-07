#!/usr/bin/env python3
"""Rebuild the actual measured dummy peer and the protected ideal submission."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

from evidence import guards, make
from vectors import check as wire_vectors
from visibility import check as erased_controls

HERE = Path(__file__).resolve().parent
PORT = 'proof/ideal-attestation'
COUNTS = re.compile(r'^verification results:: (\d+) verified, 0 errors',re.M)
NEGATIVE = re.compile(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied)',re.M)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def only(src, old, new):
    if src.count(old) != 1:
        raise ValueError('ambiguous staging: ' + old[:80])
    return src.replace(old, new)


def imports(root):
    sys.path[:0] = [str(root / PORT), str(root / 'proof/noise-packets')]
    # The parent checker imports its companion named check. This script is
    # executed as __main__; put the parent directory ahead of this one.
    import check_ideal_private_completion as parent
    return parent


def stage(root, work, p):
    boundary = p.stage_boundary(work)
    producer = p.stage_model(work)
    effects = boundary.with_name('effects.rs')
    original = (root / PORT / 'dummy_epoch.rs.in').read_text()
    request = original.split('    let mut transport=ready.established.transport;\n')
    if len(request) != 2:
        raise ValueError('changed original request')
    split = request[1].split('    let mut output=[0u8;61440+30];\n')
    if len(split) != 2:
        raise ValueError('changed original reply')
    req = '    let mut transport=ready.established.transport;\n' + split[0]
    start, end = split[1].split('    Ok(())\n',1)
    if end.strip() != '}\n}\n}':
        raise ValueError('changed response tail')
    rep = '    let mut output=[0u8;61440+30];\n' + start + '    Ok(())'
    peer = only((HERE / 'peer.rs').read_text(), '    // ORIGINAL REQUEST', req)
    peer = only(peer, '        // ORIGINAL RESPONSE', rep)
    augmented = original.rstrip()[:-1] + '\n' + peer + '\n}\n'
    effects.write_text(only(effects.read_text(),original,augmented))
    with producer.with_name('ideal_private_completion.rs').open('a') as f:
        f.write('\n' + (HERE / 'submission.rs').read_text() + '\n' + (HERE / 'header.rs').read_text())
    return boundary, producer


def run(cmd, work, expected=True):
    proc = subprocess.run(list(map(str,cmd)),cwd=work,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    match = COUNTS.search(proc.stdout)
    if expected:
        if proc.returncode or not match:
            raise RuntimeError(proc.stdout[-4800:])
        count = int(match[1])
        name = cmd[cmd.index('--crate-name')+1]
        (work/(str(name)+'.verification.txt')).write_text(match[0]+'\n')
        return count
    if not proc.returncode or not NEGATIVE.search(proc.stdout) or not re.search(r'\d+ verified, [1-9]\d* errors?',proc.stdout):
        raise RuntimeError('no semantic rejection\n'+proc.stdout[-3500:])
    if re.search(r'error\[E|timed? ?out|resource limit',proc.stdout,re.I):
        raise RuntimeError(proc.stdout[-2000:])
    return True


def crate_args(v, work):
    return [v,'--crate-type','lib','--num-threads','1','--triggers-mode','silent','--rlimit','90','--out-dir',work]


def model(root, work, v):
    base=crate_args(v, work)
    std=[*base,'--compile','--crate-name','tokenizer_std_specs','--export',work/'std.vir',root/'proof/stdlib/src/lib.rs']
    inference=[*base,'--compile','--no-cheating','--crate-name','confined_inference','--cfg','feature="decoder"',
               '--cfg','feature="tokenizer"','--export',work/'inference.vir','--import',f'tokenizer_std_specs={work}/std.vir',
               '--extern',f'tokenizer_std_specs={work}/libtokenizer_std_specs.rlib',root/'src/lib.rs']
    return {'tokenizer_std_specs':run(std,work),'inference':run(inference,work)}


def articles(root, work, v, p, b, prod):
    base=crate_args(v,work)
    bflags=[*base,'--crate-name','confined_boundary','--no-cheating']
    boundary=run([*bflags,'--compile','--export',work/'boundary.vir',b],work)
    joint=run([*base,'--crate-name','joint_environment','--no-cheating','--compile',
               '--export',work/'joint.vir',root/PORT/'joint_environment.rs'],work)
    pf=p.producer_flags(work,v)
    pf[pf.index('--num-threads')+1]='1'
    pf=[*pf,'--no-cheating','--rlimit','90']
    producer=run([*pf,'--compile',prod],work)
    return {'boundary':boundary,'joint_environment':joint,'producer':producer},bflags,pf


def negatives(work,b,prod,bflags,pf):
    cases=[
        ('accept_wrong_dummy','peer','receive','if !policy::same_bytes(&private[..length],expected.as_slice())','if false'),
        ('wrong_authenticated_length','peer','receive','body:size-25','body:size-24'),
        ('invent_request_length','owner','from_public_allocation','length:event.record_bytes-9','length:event.record_bytes-8'),
        ('ignore_address','owner','from_public_allocation','event.address.0!=self.address.0 || ',''),
        ('evaluate_wrong_length','owner','evaluate','if self.open.public_length()!=self.body.len()','if false'),
        ('invoke_wrong_true_id','owner','evaluate','submit(checkpoint,self.id,self.body','submit(checkpoint,[0;8],self.body'),
        ('release_after_wrong_response_size','owner','release','|| s.bytes!=self.pending.value.record.len()',''),
        ('subtract_wrong_header_overhead','owner','after_header','record_bytes:count as usize-16','record_bytes:count as usize-17'),
        ('substitute_post_wire_reply_count','owner','emit','self.request.reply(io,event.record_bytes-10)','self.request.reply(io,event.record_bytes-9)'),
        ('withholding_matches_both_lengths','owner','independent_deadline','attempts.last()==Some(target)','attempts.last().is_none() || attempts.last()==Some(target)'),
        ('return_success_on_cut','peer','reply','if !io.write_all(framed) {return Err(Error::Io);}','if !io.write_all(framed) {return Ok(());}'),
    ]
    outcomes={}
    for label,side,fn,old,new in cases:
        if side=='peer':
            path=b.with_name('effects.rs')
            start='pub struct AuthenticatedRequest'
            flags=[*bflags,'--verify-only-module','effects::measured_prelude::dummy_epoch']
            entry=b
        else:
            path=prod.with_name('ideal_private_completion.rs')
            start='pub struct PublicRequestAllocation'
            flags=[*pf,'--verify-only-module','ideal_private_completion']
            entry=prod
        flags.remove('--no-cheating')
        before=path.read_text()
        pos=before.index(start)
        path.write_text(before[:pos]+only(before[pos:],old,new))
        try:
            outcomes[label]=run([*flags,'--verify-function','*'+fn,entry],work,False)
        finally:
            path.write_text(before)
    return outcomes


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--sources',type=Path,default=HERE.parents[1])
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS','verus'))
    parser.add_argument('--work',type=Path)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    selected=shutil.which(str(args.verus))
    if selected is None:
        raise FileNotFoundError(f'Verus executable not found: {args.verus}')
    args.verus=Path(selected).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        work=(args.work or Path(tmp)).resolve()
        work.mkdir(parents=True,exist_ok=True)
        root=args.sources.resolve()
        guards(root,args.verus.resolve())
        p=imports(root)
        b,prod=stage(root,work,p)
        counts=model(root,work,args.verus)
        verified,bf,pf=articles(root,work,args.verus,p,b,prod)
        counts.update(verified)
        controls=negatives(work,b,prod,bf,pf)
        runtime=wire_vectors(root,work,p)
        report=make(root,args.verus.resolve(),work,counts,controls,runtime)
        report['erased_visibility']=erased_controls(work,args.verus.resolve())
        output=HERE/'evidence.json'
        if args.write:
            output.write_text(json.dumps(report,sort_keys=True,indent=2)+'\n')
        elif json.loads(output.read_bytes())!=report:
            raise ValueError('causal ideal submission evidence differs')
        print(json.dumps({'strict_verus':counts,'controls':len(controls),'wire_fixture':runtime},sort_keys=True))

if __name__=='__main__':
    main()
