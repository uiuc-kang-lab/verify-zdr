#!/usr/bin/env python3
"""Verify CV event multiplicities, the public scheduler bridge and endpoint import."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import game
import stage
from stage import HERE, OWNED, PACKET, ROOT, sha


def capture(argv,work):
    p=subprocess.run(argv,cwd=work,capture_output=True,text=True,timeout=1200)
    return p.returncode,p.stdout+p.stderr


def success(argv,work):
    rc,out=capture(argv,work)
    if rc:
        raise ValueError('command failed\n'+out)
    return out


def verified(argv,work):
    out=success(argv,work)
    count=re.findall(r'^verification results:: (\d+) verified, 0 errors\s*$',out,re.M)
    if len(count)!=1 or int(count[0])==0:
        raise ValueError('incomplete strict verification\n'+out)
    return int(count[0])


def flags(v):
    return [v,'--crate-type','lib','--num-threads','1','--triggers-mode','silent','--rlimit','60']


MUTATIONS=[
    ('reversed send order','packet_events.rs','packet_events','earlier',
     'ensures match_at(q,es,i,w(i),fd),','ensures match_at(q,es,i,w(i),fd), w(i)>i,'),
    ('one matching send reused within a query','packet_events.rs','packet_examples','one_send_two_receives',
     'number(q,es,es[i].fields,true)<=number(q,es,es[i].fields,false)',
     'number(q,es,es[i].fields,false)>0'),
    ('whole-run count implies earlier send','packet_examples.rs','packet_examples','later_sender',
     '&& !match_at(Query::InitiatorReceives,es,0,1,fd)', '&& match_at(Query::InitiatorReceives,es,0,1,fd)'),
    ('receipt issued for a different digest','application_scheduler.rs',None,'Scheduler::from_earlier',
     'e.receipt==Some(public_packet::frame(d@))','e.receipt.is_some()'),
    ('discard context alias case','application_scheduler.rs',None,'Scheduler::whole_source',
     '&&& registered_alias(t,a.0,b.0) || (origins::candidate', '&&& a.0.context==b.0.context && (origins::candidate'),
    ('remove receipt event coverage','application_scheduler.rs',None,'Scheduler::receipt_source',
     '&&& row.2 is Receipt ==> exists|i:int|', '&&& false ==> exists|i:int|'),
]


def mutations(lib,work,common):
    result={}
    for label,file,module,fn,old,new in MUTATIONS:
        path=lib.with_name(file);source=path.read_text()
        if source.count(old)!=1:
            raise ValueError('changed mutation anchor '+label)
        path.write_text(source.replace(old,new))
        try:
            select=['--verify-only-module',module] if module else ['--verify-root']
            rc,out=capture([*common,*select,'--verify-function',('*'+fn if module else fn),lib],work)
        finally:
            path.write_text(source)
        diagnostic=re.findall(r'^error: (postcondition not satisfied|precondition not satisfied|assertion failed)$',out,re.M)
        if not (rc and diagnostic and re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',out,re.M)
                and not re.search(r'error\[E|resource limit|timed out|could not find',out,re.I)):
            raise ValueError('expected semantic rejection '+label+'\n'+out)
        result[label]={'function':fn,'diagnostic':sorted(set(diagnostic))}
    return result


def runtime(lib,comparison,work,v):
    build=work/'rust';build.mkdir()
    search=['-L',f'dependency={v.parent}','-L',f'dependency={build}']
    argv=['rustc','--edition=2021','--crate-type','rlib','--out-dir',build,*search,'--extern',f'vstd={v.parent}/libvstd.rlib']
    success([*argv,'--crate-name','confined_boundary',comparison],build)
    success([*argv,'--crate-name','application_scheduler','--extern',f'confined_boundary={build}/libconfined_boundary.rlib',lib],build)
    shutil.copyfile(PACKET/'application_scheduler_vectors.rs', build/'application_scheduler_vectors.rs')
    shutil.copyfile(HERE/'fixture.rs',build/'fixture.rs')
    success(['rustc','--edition=2021',*search,'--extern',f'application_scheduler={build}/libapplication_scheduler.rlib',
             '-o',build/'fixture',build/'fixture.rs'],build)
    out=success([build/'fixture'],build).strip()
    if out!='two contexts: earlier foreign publication, later equal local publication, stable Missing, local Unique':
        raise ValueError('different fixture outcome')
    return out


def scheduler(work,v):
    lib,comparison=stage.scheduler(work/'joined',v)
    args=flags(v)+['--out-dir',work]
    export=work/'comparison.vir'
    n=verified([*args,'--no-cheating','--compile','--export',export,'--crate-name','confined_boundary',comparison],work)
    common=args+['--crate-name','application_scheduler','--import',f'confined_boundary={export}',
                 '--extern',f'confined_boundary={work}/libconfined_boundary.rlib']
    count=verified([*common,'--no-cheating',lib],work)
    return {'strict_byte_comparison':n,'strict_scheduler':count,'runtime':runtime(lib,comparison,work,v),
            'controls':mutations(lib,work,common),'module_sha256':sha(lib.with_name('packet_events.rs')),
            'staged_application_sha256':sha(lib),'staged_packet_export_sha256':sha(lib.with_name('packet_export.rs'))}


def endpoint(work,v):
    lib=stage.endpoint(work/'endpoints')
    return {'strict_owned_endpoint':verified([*flags(v),'--crate-name','confined_boundary','--no-cheating',lib],work),
            'module_sha256':sha(lib.with_name('packet_events.rs'))}


def report(scheduler,endpoint,game_result,v):
    src=sha(HERE/'events.rs')
    if scheduler['module_sha256']!=src or endpoint['module_sha256']!=src:
        raise ValueError('event module mismatch')
    costs=HERE.parent/'packet-authentication-cost/evidence.json'
    cost_hash='2d3dd0cdfbc43eaeee4bf7d43b10ded2bea7602ab0ed231260e4efaee8eb6795'
    if sha(costs)!=cost_hash:
        raise ValueError('different directional authentication cost')
    fixed=json.loads(costs.read_bytes())
    if fixed['game_sha256']!=game_result['game_sha256'] or any(
        fixed['expression_sha256'][q]!=game_result['query_expression_sha256'][q]
        for q in ('initiator_receives','responder_receives')):
        raise ValueError('directional query expression mismatch')
    parent=json.loads((OWNED/'evidence.json').read_bytes())
    for name,expected in parent['tools_sha256'].items():
        if sha(v.parent/name)!=expected:
            raise ValueError('changed verifier '+name)
    files=[p for p in HERE.iterdir() if p.suffix in ('.rs','.py','.md')]
    files.extend([PACKET/name for name in ('check_response_origin_uniqueness.py','response_origin_uniqueness.rs','public_origin.rs',
                 'length_dummy.rs','prepare_dummy_game.py','prepare_packets.py','application_scheduler_vectors.rs')])
    files.extend([ROOT/'tee/boundary/src/offer.rs',ROOT/'tee/boundary/src/packet_game.rs',OWNED/'stage.py'])
    return {'schema':1,'parents_sha256':{'proof/owned-noise-exchange/evidence.json':stage.OWNED_PIN,
            'proof/noise-packets/response_origin_uniqueness_evidence.json':stage.SCHEDULER_PIN,
            'proof/noise-packets/length-dummy-evidence.json':game.PIN,
            'proof/packet-authentication-cost/evidence.json':cost_hash},'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in files},
            'tools_sha256':parent['tools_sha256'],'game':game_result,'scheduler':scheduler,'endpoint':endpoint,
            'whole_run_ordered':False,'chronology_requires_prefix_counts':True,'local_context_alias_alternative':True,
            'requires_same_execution_cv_occurrences_and_addressed_scheduler_rows':True,'deployment_bound':False}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    parser.add_argument('--check',action='store_true')
    args=parser.parse_args()
    if not args.verus:
        parser.error('source scripts/env.sh or give --verus')
    v=args.verus.resolve()
    with tempfile.TemporaryDirectory(prefix='packet-origin-') as temp:
        w=Path(temp); computation=game.replay(w); sched=scheduler(w,v); app=endpoint(w,v)
    result=json.dumps(report(sched,app,computation,v),sort_keys=True,indent=2)+'\n'
    if args.check:
        if result!=(HERE/'evidence.json').read_text():
            raise ValueError('different origin evidence')
        print('matched CV packet origin evidence')
    else:
        print(result,end='')
