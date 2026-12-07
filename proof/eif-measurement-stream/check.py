#!/usr/bin/env python3
"""Rebuild the section-routing theorem and compare with the checked-in receipt."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from reader import generate, payload_interface, require
from replay import replay

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
MEASURE='tee/release/eif_measurements.py'
PAYLOAD='tee/release/eif_payloads.py'


def sha(data):
    return hashlib.sha256(data).hexdigest()


def run(verus, work, body, expected=None):
    (work/'stream.rs').write_text(body)
    command=[str(verus),'--crate-type','lib','--crate-name','eif_stream','--num-threads','1',
             '--triggers-mode','silent','--no-cheating','--out-dir',str(work),str(work/'stream.rs')]
    p=subprocess.run(command,text=True,capture_output=True,cwd=work,timeout=120)
    log=p.stdout+p.stderr
    if expected is not None:
        require(p.returncode!=0 and 'verification results::' in log and
                'resource limit' not in log.lower() and 'timed out' not in log.lower()
                and 'error: assertion failed' in log,log)
        target=log[log.index('error: assertion failed'):]
        require(expected in target,log)
        return expected
    match=re.search(r'^verification results:: (\d+) verified, 0 errors$',log,re.M)
    require(p.returncode==0 and match is not None and 'partial verification' not in log,log)
    return int(match[1])


def replace(text,before,after):
    require(text.count(before)==1,'expected one occurrence of '+before)
    return text.replace(before,after)


def verify(root,verus,work):
    source=(root/MEASURE).read_text()
    router=generate(source)
    payload_interface((root/PAYLOAD).read_text())
    model=(HERE/'stream.rs').read_text()
    def linked(r):
        return replace(model,'ROUTING_FROM_READER',r)
    checked=run(verus,work,linked(router))
    mutants={}
    for key,old,new,diagnostic in [
            ('swapped_ramdisks','bootstrap_hash if ramdisks == 0 else app_hash',
             'app_hash if ramdisks == 0 else bootstrap_hash','assert(r=='),
            ('missing_later_ramdisk','ramdisks += 1','ramdisks += 0','assert(n=='),
            ('omitted_kernel','if kind in (KERNEL, CMDLINE):','if kind in (CMDLINE,):','assert(r==')]:
        mutants[key]=run(verus,work,linked(generate(replace(source,old,new))),diagnostic)
    structural={}
    for key,old,new in [
            ('skipped_payload_accounting','self.account(data)','self.account(b"")'),
            ('omitted_section_completion',"if stream.remaining:",'if False:'),
            ('omitted_crc_header','zlib.crc32(raw[:-4])','zlib.crc32(raw)'),
            ('changed_pcr_extension','bytes(48) + h.digest()','h.digest()')]:
        try:
            generate(replace(source,old,new))
        except ValueError:
            structural[key]='rejected'
        else:
            raise ValueError('missed reader change: '+key)
    return {'schema':'eif-measurement-stream-v1','theorem':'signed_measurements',
            'inputs_sha256':{p:sha((root/p).read_bytes()) for p in (MEASURE,PAYLOAD)},
            'article_sha256':{p:sha((HERE/p).read_bytes()) for p in ('check.py','stream.rs','reader.py','replay.py')},
            'tools_sha256':{'verus':sha(verus.read_bytes()),'z3':sha((verus.parent/'z3').read_bytes())},
            'lowered_route_sha256':sha(router.encode()),'strict_obligations':checked,
            'formal_controls':mutants,'source_controls':structural, 'executable_checks':replay(root,work),
            'scope':{'format':'aarch64 EIF v4','all_finite_partitions':True,
                     'inputs':['whole EIF','CRC excluding stored CRC','PCR0','PCR1','PCR2'],
                     'hash_and_io_contracts':True,'deployment_artifact_verified':False,
                     'hardware_measurement_observed':False}}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--check',action='store_true')
    parser.add_argument('--sources',type=Path,default=ROOT)
    args=parser.parse_args()
    verus=Path(os.environ['ZDR_VERUS']).resolve()
    with tempfile.TemporaryDirectory() as tmp:
        result=verify(args.sources.resolve(),verus,Path(tmp))
    output=json.dumps(result,sort_keys=True,indent=2)+'\n'
    if args.check:
        require((HERE/'evidence.json').read_text()==output,'receipt differs')
        print('Verified exact EIF hash inputs across arbitrary section read partitions')
    else:
        print(output,end='')


if __name__=='__main__':
    main()
