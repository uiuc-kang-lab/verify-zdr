#!/usr/bin/env python3
"""Verify the compiled stopping observer's scan cost and replay public archive counters."""
import argparse
from copy import deepcopy
from fractions import Fraction
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import native_relay_stopping as archive
import stop_observer_cost as cost

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
NOISE=HERE.parent/'noise-packets'
MONITOR=HERE/'stopped_public_observer.rs'
RUNTIME=NOISE/'packet_runtime_envelope.rs'
SOURCE=HERE/'stop_observer_cost.rs'
VECTORS=HERE/'stop_observer_cost_vectors.rs'
PARENTS={
    HERE/'stopped_public_observer_evidence.json':'e3e55dc2334d1d19c48a359fb15b441971eddbf79e3e445ef7f4ba6ddd070929',
    NOISE/'packet_runtime_envelope_evidence.json':'099f56901acae105ddd9e096bde60679c12b750ff4efe5b3620f3d2b33d5f2bb',
}
ENTRY='use vstd::prelude::*;\ninclude!("monitor.rs");\n#[path="pricing.rs"] pub mod pricing;\ninclude!("cost.rs");\n'
KINDS=('read','write')
PHASES=archive.PHASES
ENDPOINTS=('relay','original/client','original/service','framed/client','framed/service')
CASES=(
    ('waive_compile','compile','Work{compile:1,checks:0,views:0,visits:0,bytes:0,arrivals:0,votes:0})\n}', 'Work{compile:0,checks:0,views:0,visits:0,bytes:0,arrivals:0,votes:0})\n}'),
    ('skip_empty_check','lifted','w.views+=1;w.checks+=1;w.visits+=v','w.views+=1;w.visits+=v'),
    ('skip_prefix_view','lifted','let h=slice_subrange(xs,0,n);w.views+=1;', 'let h=slice_subrange(xs,0,n);'),
    ('skip_nonmatching_byte','scan','bytes+=1;t.bytes[0]==b','if t.kind==s.kind {bytes+=1;}t.bytes[0]==b'),
    ('skip_rescan_visit','scan','let t=&h[i].token;visits+=1;', 'let t=&h[i].token;if i==0{visits+=1;}'),
    ('continue_after_terminal','lifted','while !by_rule && !terminal && n<xs.len()', 'while !by_rule && n<xs.len()'),
    ('invert_lifted_vote','lifted','bit:p.flip!=by_rule','bit:p.flip==by_rule'),
    ('linear_scan_ceiling','bounded','1+n,1+n,tri(n),if s.first', '1+n,1+n,n,if s.first'),
    ('drop_remainder','runtime','remainder_cap+pricing::allowance(bill(s,w,n,prices))<=total_cap','pricing::allowance(bill(s,w,n,prices))<=total_cap'),
)
def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def relative(path):
    return str(path.relative_to(ROOT))

def run(command,w,check=True):
    result=subprocess.run(command,cwd=w,capture_output=True,text=True,timeout=180)
    text=result.stdout+result.stderr
    if check and result.returncode:
        raise ValueError(f'command failed ({result.returncode})\n'+text)
    return result.returncode,text

def parents(v):
    tools=None
    for path,frozen in PARENTS.items():
        if sha(path)!=frozen:raise ValueError('different predecessor '+path.name)
        doc=json.loads(path.read_text())
        for key in ('inputs_sha256','input_sha256','parents_sha256'):
            for name,expected in doc.get(key,{}).items():
                if sha(ROOT/name)!=expected:raise ValueError('different predecessor component '+name)
        if tools is not None and tools!=doc['tools_sha256']:raise ValueError('different tools')
        tools=doc['tools_sha256']
    for name,expected in tools.items():
        if sha(v.parent/name)!=expected:raise ValueError('different verifier '+name)
    return tools

def one(exe,rows,selection,end=0,flip=False):
    kind,phase,destination,n,first=selection
    payload=''.join('\t'.join(map(str,(KINDS.index(r['kind']),PHASES.index(r['phase']),ENDPOINTS.index(r['source']),
                                     ENDPOINTS.index(r['destination']),r['bytes'])))+'\n' for r in rows)
    args=[str(KINDS.index(kind)),str(PHASES.index(phase)),str(ENDPOINTS.index(destination)),str(n),first,str(end),str(int(flip))]
    p=subprocess.run([exe,*args],input=payload,capture_output=True,text=True,check=True,timeout=15)
    seen=0;matches=0;terminal=False;by_rule=n==0;bytes_read=0
    for r in rows:
        if by_rule or terminal:break
        seen+=1
        matches+=r['kind']==kind and r['phase']==phase and r['destination']==destination and (first=='-' or r['bytes'].startswith(first))
        terminal=seen==end
        by_rule=matches>=n
        if first!='-':bytes_read+=sum(bool(t['bytes']) for t in rows[:seen])
    count=cost.caps(seen,first!='-');count['payload_read']=bytes_read
    expected=[str(seen),str(by_rule).lower(),str(terminal).lower(),str(by_rule!=flip).lower(),*map(str,count.values())]
    if p.stdout.split()!=expected:raise ValueError('different cut, vote or operation counts')
    report={'seen':seen,'by_rule':by_rule,'terminal':terminal,'work':count}
    if end==0:
        calls=0;references=0
        written=archive.after_writes(phase,destination,n)
        def predicate(h):
            nonlocal calls,references
            if type(h) is not tuple:raise ValueError('archive reader changed the prefix representation')
            calls+=1;references+=len(h)
            if first=='-' and kind=='write':return written(h)
            return sum(t['kind']==kind and t['phase']==phase and t['destination']==destination and
                       (first=='-' or t['bytes'].startswith(first)) for t in h)>=n
        raw=archive.cut(rows,predicate)
        if (raw['events']!=rows[:seen] or (raw['reason']=='public stop')!=by_rule or
                calls!=count['predicate'] or references!=count['scan_visit']):
            raise ValueError('different Python public archive cut or tuple construction cost')
        report['python_tuple_reference_copies']=references
    return report

def examples(exe):
    choices={'empty':('write','first','framed/service',0,'-'),'partial':('write','first','framed/service',2,'-'),
             'byte_1a':('write','response','framed/client',1,'1a'),'byte_24':('write','response','framed/client',1,'24'),
             'exhausted':('write','receipt','original/service',100,'-')}
    result={}
    for case,cpu in [('honest','max'),('honest','cortex-a53'),('model-answer','max')]:
        rows=archive.archived(case,cpu);key=cpu+'/'+case
        result[key]={name:one(exe,rows,q,flip=i%2==1) for i,(name,q) in enumerate(choices.items())}
    # Nonempty metadata mismatch still inspects a byte. Empty payloads do not.
    base=dict(kind='read',phase='first',source='original/client',destination='relay')
    rows=[dict(base,bytes=b) for b in ('ff','','aa','bb')]
    selection=('write','receipt','framed/client',1,'ff')
    result['synthetic_terminal']=one(exe,rows,selection,3)
    result['synthetic_no_input']=one(exe,[],selection,flip=True)
    if result['synthetic_terminal']['work']['payload_read']!=4:raise ValueError('different eager reads')
    return result

def pricing_examples():
    # These exact prices are an arithmetic fixture, in one declared operation unit.
    spec={'token_cap':4,'payload_probe':True,'unit_upper':dict.fromkeys(cost.CLASSES,'1/2'),
          'remaining_adversary_environment_upper':'11/3'}
    resource=cost.envelope.template(1,1,2,'1',None)
    result=cost.packet(spec,resource);report=result['observer'];expected=Fraction(18)+Fraction(11,3)
    if Fraction(report['adversary_environment_upper'])!=expected:raise ValueError('different rational total')
    control=deepcopy(resource);control['operation_cost']['time']['upper']=str(expected)
    exact=cost.envelope.evaluate(control)
    if exact!=result['packet_runtime'] or len(exact['runtime_upper'])!=35:raise ValueError('different signed aliases')
    limits=exact['runtime_upper']
    retained=deepcopy(resource);retained['operation_cost']['time']={'lower':'1/2','upper':'30'}
    if cost.packet(spec,retained)['packet_runtime']!=cost.envelope.evaluate(retained):
        raise ValueError('previous declared time interval changed')
    too_small=deepcopy(resource);too_small['operation_cost']['time']={'lower':'0','upper':'5'}
    try:cost.packet(spec,too_small)
    except ValueError:pass
    else:raise ValueError('undersized existing time upper was accepted')
    boundary=cost.caps(cost.LIMIT,True)
    if boundary['scan_visit']>cost.U64_MAX or cost.LIMIT!=6074000999 or boundary['scan_visit']!=18446744070963499500:
        raise ValueError('wrong largest representable horizon for the selected 64-bit verifier')
    for k,v in [('token_cap',True),('token_cap',cost.LIMIT+1),('payload_probe',0),('remaining_adversary_environment_upper','-1')]:
        bad=dict(spec);bad[k]=v
        try:cost.price(bad)
        except ValueError:pass
        else:raise ValueError('invalid cost domain accepted')
    return {'inputs':spec,'observer':report,'runtime_aliases':len(limits),'time_1':limits['time_1'],'time_37':limits['time_37'],
            'runtime_upper_sha256':cost.envelope.risk.digest(limits),'largest_supported_token_cap':cost.LIMIT,
            'largest_scan_visits':boundary['scan_visit'],'existing_time_interval':retained['operation_cost']['time']}

def verify(w,v):
    tools=parents(v);entry=w/'lib.rs';entry.write_text(ENTRY);local=w/'cost.rs'
    for src,dst in [(MONITOR,w/'monitor.rs'),(RUNTIME,w/'pricing.rs'),(SOURCE,local)]:shutil.copyfile(src,dst)
    args=[v,'--num-threads','1','--triggers-mode','silent','--crate-name','stop','--crate-type','lib','--out-dir',w]
    _,log=run([*args,'--no-cheating','--compile',entry],w)
    m=re.search(r'^verification results:: (\d+) verified, 0 errors\s*$',log,re.M)
    if not m or 'partial verification' in log:raise ValueError('strict verifier replay failed\n'+log)
    neg={};src=local.read_text()
    for name,fn,old,new in CASES:
        if src.count(old)!=1:raise ValueError('ambiguous mutation '+name)
        local.write_text(src.replace(old,new))
        try:rc,err=run([*args,'--verify-only-module','stop_cost','--verify-function','*'+fn,entry],w,False)
        finally:local.write_text(src)
        hit=re.search(r'^error: (assertion failed|postcondition not satisfied|precondition not satisfied|invariant not satisfied (?:at end of loop body|before loop))$',err,re.M)
        if not rc or not hit or 'cost.rs:' not in err or re.search(r'error\[E|resource limit|rlimit|timed? ?out|timeout|internal error',err,re.I):
            raise ValueError('mutation failed ambiguously '+name+'\n'+err)
        neg[name]=hit[1]
    with tempfile.TemporaryDirectory(prefix='stop-cost-exe-',dir=os.environ.get('ZDR_EXEC_TMP','/tmp')) as scratch:
        exe=Path(scratch)/'cost'
        run(['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols','-L',f'dependency={v.parent}',
             '--extern',f'stop={w}/libstop.rlib',VECTORS,'-o',exe],w)
        fixtures=examples(exe)
    inputs=(Path(__file__).resolve(),SOURCE,VECTORS,HERE/'stop_observer_cost.py',MONITOR,RUNTIME,
            HERE/'native_relay_stopping.py',NOISE/'packet_runtime_envelope.py',HERE/'stop_observer_cost.md')
    return dict(parents_sha256={relative(p):h for p,h in PARENTS.items()},inputs_sha256={relative(p):sha(p) for p in inputs},
                tools_sha256=tools,staged_entry_sha256=sha(entry),strict_observer_and_runtime=int(m[1]),
                semantic_controls=neg,archived_and_synthetic=fixtures,signed_runtime_fixture=pricing_examples())

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'));args=parser.parse_args()
    if not args.verus:parser.error('source scripts/env.sh or provide --verus')
    with tempfile.TemporaryDirectory(prefix='stop-observer-cost-') as d:
        print(json.dumps(verify(Path(d),args.verus.resolve()),sort_keys=True,indent=2))
