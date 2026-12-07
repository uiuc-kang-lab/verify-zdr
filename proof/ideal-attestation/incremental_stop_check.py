#!/usr/bin/env python3
"""Verify the online Matches rule, exact counters and signed runtime accounting."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import check_stop_observer_cost as base

HERE,ROOT=base.HERE,base.ROOT
PARENT=HERE/'stop_observer_cost_evidence.json'
PIN='61121d9999f316d45388a1c3af67c47ad4377bfb6ce173e03db815f61d41ceef'
SOURCE=HERE/'incremental_stop.rs'
VECTORS=HERE/'incremental_stop_vectors.rs'
DOC=HERE/'incremental_stop.md'
ENTRY=base.ENTRY+'include!("incremental_stop.rs");\n'
CASES=(
    ('discard_empty_vote','new','let passed=program.selection.occurrence==0;', 'let passed=false;'),
    ('skip_empty_threshold','new','        work.checks+=1;', ''),
    ('ignore_occurrence_threshold','observe','self.passed=self.hits>=s.occurrence;', 'self.passed=self.hits>0;'),
    ('drop_terminal_on_tie','observe','self.ended=t.terminal;', 'self.ended=t.terminal && self.hits<s.occurrence;'),
    ('lose_prior_match','observe','self.hits+=1;', 'self.hits=1;'),
    ('waive_mismatched_probe','observe','self.work.bytes+=1;item.bytes[0]==b','if item.kind==s.kind{self.work.bytes+=1;}item.bytes[0]==b'),
    ('charge_disabled_probe','observe','None=>true,','None=>{self.work.bytes+=1;true},'),
    ('omit_later_visit','observe','self.work.visits+=1;', 'if self.n==0{self.work.visits+=1;}'),
    ('invert_vote','finish','bit:self.program.flip!=self.passed','bit:self.program.flip==self.passed'),
    ('allow_silent_rescan','bounded','0nat,n,if probe{n}else{0nat}', '0nat,0nat,if probe{n}else{0nat}'),
    ('omit_arrival_charge','bounded','if probe{n}else{0nat},n,1nat','if probe{n}else{0nat},0nat,1nat'),
    ('ignore_remaining_adversary_work','runtime','remainder_cap+pricing::allowance(bill(probe,w,n,prices))<=total_cap',
        'pricing::allowance(bill(probe,w,n,prices))<=total_cap'),
)

def inherited(v):
    tools=base.parents(v)
    if base.sha(PARENT)!=PIN:raise ValueError('different stopping cost predecessor')
    record=json.loads(PARENT.read_text())
    for name,digest in (record['inputs_sha256']|record['parents_sha256']).items():
        if base.sha(ROOT/name)!=digest:raise ValueError('changed stopping cost input '+name)
    if record['tools_sha256']!=tools:raise ValueError('different tool chain')
    return tools,record

def one(exe,rows,selection,end=0,flip=False,malformed_suffix=False):
    kind,phase,destination,occurrence,first=selection
    args=[base.KINDS.index(kind),base.PHASES.index(phase),base.ENDPOINTS.index(destination),occurrence,first,end,int(flip)]
    def line(t):
        return '\t'.join(map(str,(base.KINDS.index(t['kind']),base.PHASES.index(t['phase']),base.ENDPOINTS.index(t['source']),
                                 base.ENDPOINTS.index(t['destination']),t['bytes'])))
    stream=''.join(line(t)+'\n' for t in rows)+('invalid post-cut token\n' if malformed_suffix else '')
    proc=subprocess.run([exe,*map(str,args)],input=stream,text=True,capture_output=True,timeout=20,check=True)
    fields=proc.stdout.split()
    def predicate(history):
        return sum(t['kind']==kind and t['phase']==phase and t['destination']==destination and
                   (first=='-' or t['bytes'].startswith(first)) for t in history)>=occurrence
    raw=base.archive.cut(rows if end==0 else rows[:end],predicate)
    h=raw['events'];n=len(h);passed=raw['reason']=='public stop';terminal=end!=0 and end==n
    if fields[:4]!=[str(n),str(passed).lower(),str(terminal).lower(),str(flip!=passed).lower()]:
        raise ValueError('different public stop, terminal or vote in original and online observer')
    present=[int(first!='-' and bool(t['bytes'])) for t in h]
    reads=sum(present);visits=n*(n+1)//2
    old_reads=sum((n-i)*byte for i,byte in enumerate(present))
    actual=list(map(int,fields[4:]))
    linear=[1,n+1,0,n,reads,n,1];previous=[1,n+1,n+1,visits,old_reads,n,1]
    if actual!=linear+previous:raise ValueError('different exact one-pass or prior counts')
    return {'seen':n,'rule':passed,'terminal':terminal,'bit':passed!=flip,
            'incremental':dict(zip(base.cost.CLASSES,linear,strict=True)),'rescan':dict(zip(base.cost.CLASSES,previous,strict=True))}

def vectors(exe,parent):
    choices={'empty':('write','first','framed/service',0,'-'),'partial':('write','first','framed/service',2,'-'),
        'byte_1a':('write','response','framed/client',1,'1a'),'byte_24':('write','response','framed/client',1,'24'),
        'exhausted':('write','receipt','original/service',100,'-')}
    result={}
    for case,cpu in [('honest','max'),('honest','cortex-a53'),('model-answer','max')]:
        key=cpu+'/'+case;rows=base.archive.archived(case,cpu);result[key]={}
        for i,(name,choice) in enumerate(choices.items()):
            out=one(exe,rows,choice,flip=i%2==1);old=parent['archived_and_synthetic'][key][name]
            if (out['seen'],out['rule'],out['terminal'],out['rescan'])!=(old['seen'],old['by_rule'],old['terminal'],old['work']):
                raise ValueError('changed actual archived cut or previous arithmetic')
            result[key][name]=out
    t=dict(kind='read',phase='first',source='original/client',destination='relay')
    rows=[dict(t,bytes=b) for b in ('ff','','aa','bb')]
    probe=('write','receipt','framed/client',1,'ff');match=('read','first','relay',1,'aa')
    result['synthetic']={
        'empty_exhaustion':one(exe,[],probe),'empty_stop_unread':one(exe,[],choices['empty'],malformed_suffix=True),
        'terminal_before_match':one(exe,rows[:2],match,2,True,True),
        'simultaneous_stop_terminal':one(exe,rows[:3],match,3,False,True),
        'metadata_mismatch_and_empty_payload':one(exe,rows,probe,3),
        'threshold_and_unread_suffix':one(exe,rows[:3],match,malformed_suffix=True),
        'second_occurrence':one(exe,rows,('read','first','relay',2,'-'),flip=True),
    }
    return result

def verify(w,v):
    tools,parent=inherited(v)
    for src,name in [(base.MONITOR,'monitor.rs'),(base.RUNTIME,'pricing.rs'),(base.SOURCE,'cost.rs'),(SOURCE,SOURCE.name)]:
        shutil.copyfile(src,w/name)
    entry=w/'lib.rs';entry.write_text(ENTRY)
    if hashlib.sha256(base.ENTRY.encode()).hexdigest()!=parent['staged_entry_sha256']:raise ValueError('prior entry mismatch')
    cmd=[v,'--num-threads','1','--triggers-mode','silent','--crate-name','stop','--crate-type','lib','--out-dir',w]
    _,log=base.run([*cmd,'--no-cheating','--compile',entry],w)
    m=re.search(r'^verification results:: (\d+) verified, 0 errors\s*$',log,re.M)
    if not m or 'partial verification' in log or int(m[1])<=parent['strict_observer_and_runtime']:raise ValueError('incomplete strict proof\n'+log)
    neg={};local=w/SOURCE.name;s=local.read_text()
    for name,fn,old,new in CASES:
        if s.count(old)!=1:raise ValueError('ambiguous mutation '+name)
        local.write_text(s.replace(old,new))
        try:rc,err=base.run([*cmd,'--verify-only-module','incremental_stop','--verify-function','*'+fn,entry],w,False)
        finally:local.write_text(s)
        fail=re.search(r'^error: (postcondition not satisfied|assertion failed|precondition not satisfied|invariant not satisfied (?:before loop|at end of loop body))$',err,re.M)
        if not rc or not fail or SOURCE.name+':' not in err or not re.search(r'^verification results:: \d+ verified, [1-9]\d* errors?',err,re.M) or re.search(r'error\[E|resource limit|rlimit|timed? ?out|timeout|internal error',err,re.I):
            raise ValueError('invalid semantic control '+name+'\n'+err)
        neg[name]=fail[1]
    with tempfile.TemporaryDirectory(prefix='incremental-stop-exe-',dir=os.environ.get('ZDR_EXEC_TMP','/tmp')) as tmp:
        exe=Path(tmp)/'observer'
        base.run(['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols','-L',f'dependency={v.parent}',
                 '--extern',f'stop={w}/libstop.rlib',VECTORS,'-o',exe],w)
        fixtures=vectors(exe,parent)
    inputs=(Path(__file__).resolve(),SOURCE,VECTORS,DOC,Path(base.__file__).resolve(),base.MONITOR,base.RUNTIME,base.SOURCE)
    return dict(parents_sha256={base.relative(PARENT):PIN},inputs_sha256={base.relative(p):base.sha(p) for p in inputs},
                tools_sha256=tools,staged_entry_sha256=base.sha(entry),restored_entry_sha256=parent['staged_entry_sha256'],
                strict_incremental_and_rescanning_observers=int(m[1]),semantic_controls=neg,archived_and_synthetic=fixtures)

if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'));args=parser.parse_args()
    if not args.verus:parser.error('supply --verus or source scripts/env.sh')
    with tempfile.TemporaryDirectory(prefix='incremental-stop-') as d:
        print(json.dumps(verify(Path(d),args.verus.resolve()),indent=2,sort_keys=True))
