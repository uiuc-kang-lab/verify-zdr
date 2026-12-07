#!/usr/bin/env python3
"""Join a measured whole-observer experiment to the sealed packet theorem on public-history fibers."""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import check_measured_application as measured
import check_middle_packet_reduction as middle

HERE, ROOT = measured.HERE, measured.ROOT
GROUPS = HERE/'conditioned_packet_groups.rs'
ARTICLE = HERE/'conditioned_packet_application.rs'
BOOT = HERE/'conditioned_packet_boot.rs'
COUNTER = HERE/'conditioned_packet_counterexample.rs'
VECTORS = HERE/'conditioned_packet_application_vectors.py'


def stage(w, recorded=None):
    # Reproduce each proof with its own independent parent before joining their
    # extensions to the identical shared #291 world, finite law, and observers.
    base, _ = measured.joint.stage(w/'base')
    expr, _ = middle.stage(w/'machine')
    entry = measured.stage(w/'measured')
    if recorded is not None:
        for subdir, parent in (('machine', MIDDLE), ('measured', MEASURED)):
            if measured.joint.staged_sources(w/subdir)!=recorded[parent]['staged_experiment_sha256']:
                raise ValueError('different full predecessor stage: '+parent.name)
    stem = base.read_text()
    if not expr.read_text().startswith(stem) or not entry.read_text().startswith(stem):
        raise ValueError("different shared joint application")
    for f in expr.parent.iterdir():
        dst = entry.with_name(f.name)
        if f.is_file() and not dst.exists():
            shutil.copyfile(f,dst)
        elif f.is_file() and f.name != entry.name and f.read_bytes()!=dst.read_bytes():
            raise ValueError("different shared module "+f.name)
    with entry.open('a') as output:
        output.write(expr.read_text()[len(stem):])
        for f in (GROUPS,ARTICLE,COUNTER,BOOT):
            shutil.copyfile(f,entry.with_name(f.name))
            output.write(f'\ninclude!("{f.name}");\n')
    return entry


def flags(w,v):
    args=middle.flags(w,v)
    args[args.index('--crate-name')+1]='conditioned_packet_application'
    return args


RUN = HERE/'conditioned_packet_vectors.rs'
MEASURED = HERE/'measured_application_evidence.json'
MIDDLE = HERE/'middle_packet_reduction_evidence.json'
PINS = {MEASURED:'54cca1ff1cc4e1bf0df492a2b73a3396bda79c7e89c8c34373074109885f7f6e',
        MIDDLE:'ac8a9fdcf8639379e74e882f03f33117874f3d88947858a68ee2c143a057ebae'}

CONTROLS = (
    (GROUPS,'public_fibers','append_row','discard_duplicate_endpoint','rows:old.rows.push(t)','rows:old.rows'),
    (GROUPS,'public_fibers','append_row','group_on_final_event','if old.history==t.0.1','if old.history.last()==t.0.1.last()'),
    (ARTICLE,'conditioned_packet','votes','double_local_sample_weight','seq![(b.history,1nat)]','seq![(b.history,2nat)]'),
    (ARTICLE,'conditioned_packet','votes','double_challenger_multiplicity','pushforward(b.rows,self.extract)}','trial_sampling::copies(pushforward(b.rows,self.extract),2)}'),
    (ARTICLE,'conditioned_packet','point','discard_local_public_history','(self.cfg.draw)(e.1,i,b)','(self.cfg.draw)(Seq::empty(),i,b)'),
    (ARTICLE,'conditioned_packet','local','lose_observer_realization','&&& (self.cfg.observer)(b.history)==self.strat(b.history)','&&& true'),
    (ARTICLE,'conditioned_packet','local','use_unit_fiber_denominator','packet_instance::allowance(self.mass(b),a)','packet_instance::allowance(weight(fair(self.h.bits())),a)'),
    (ARTICLE,'conditioned_packet','complete','forget_private_port_game','self.g0==P0::game(),self.g1==P1::game()','self.g0==P0::game()'),
    (ARTICLE,'conditioned_packet','complete','drop_conditional_packet_term','left.limit(p.setup(),self.h.rounds)+self.allowance(p.setup(),rates)+right.limit','left.limit(p.setup(),self.h.rounds)+right.limit'),
    (ARTICLE,'conditioned_packet','complete','drop_suffix_multiplicity','let cost=q*p.bad()+charge','let cost=p.bad()+charge'),
    (ARTICLE,'conditioned_packet','uniform','weaken_uniform_domination','reported(c.counts,c.nums)*d<=n*c.den','reported(c.counts,c.nums)*d<=n*c.den+d'),
    (BOOT,'public_packet_boot','public_bit','reconstruct_from_final_event','h.len()>0 && h[0]==1}','h.len()>0 && h[h.len()-1]==1}'),
    (COUNTER,'correlation_example','evaluate','substitute_independent_challenger','pub open spec fn actual()->Law<(bool,Seed<bool>)>{seq![((false,seed(false)),2nat),((true,seed(true)),2nat)]}',
     'pub open spec fn actual()->Law<(bool,Seed<bool>)>{independent()}'),
)


def parents(v):
    recorded={}
    for parent, pin in PINS.items():
        if measured.sha(parent)!=pin:
            raise ValueError('changed parent '+parent.name)
        data=json.loads(parent.read_bytes())
        for field in ('parents_sha256','inputs_sha256'):
            for n,h in data[field].items():
                if measured.sha(ROOT/n)!=h:
                    raise ValueError('changed input '+n)
        for n,h in data['tools_sha256'].items():
            if measured.sha(v.parent/n)!=h:
                raise ValueError('changed tool '+n)
        recorded[parent]=data
    return recorded


def controls(w,v,entry):
    errors={}
    for f,mod,func,label,before,after in CONTROLS:
        target=entry.with_name(f.name)
        if target.read_text()!=f.read_text() or target.read_text().count(before)!=1:
            raise ValueError('changed control '+label)
        old=target.read_text()
        target.write_text(old.replace(before,after))
        try:
            rc,log=measured.joint.private.cp.capture([*flags(w,v),'--verify-only-module',mod,'--verify-function','*'+func,entry],w,ok=False)
        finally:
            target.write_text(old)
        error=re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied|requires not satisfied)$',log,re.M)
        if (not rc or not error or not re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log)
                or not re.search(re.escape(target.name)+r':\d+:\d+',log)
                or re.search(r'error\[E|resource limit|rlimit|timeout|timed out|internal error',log,re.I)):
            raise ValueError('expected semantic rejection of '+label+'\n'+log)
        errors[label]=error[1]
    return errors


def sealed(w,v):
    with tempfile.TemporaryDirectory(prefix='public-prefix-sealed-',dir=os.environ.get('ZDR_EXEC_TMP','/tmp')) as temp:
        exe=Path(temp)/'sealed'
        measured.joint.private.cp.capture(['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols',
            '-L',f'dependency={w}','-L',f'dependency={v.parent}','--extern',
            f'conditioned_packet_application={w}/libconditioned_packet_application.rlib',
            '--extern',f'query_driver={w}/libquery_driver.rlib',RUN,'-o',exe],w)
        result=measured.joint.private.cp.capture([exe],w)[1].strip()
    want='128 weighted sealed tickets, prefix accepts [48, 32] versus [16, 32], marginal product [64, 64], two orientations'
    if result!=want:raise ValueError('unexpected sealed output: '+result)
    return result


def finish(w,v,counts):
    from conditioned_packet_application_vectors import vectors
    recorded=parents(v)
    if {k:n for k,n in counts.items() if k!='query_driver'}!=recorded[MEASURED]['strict_addressed_prerequisites']:
        raise ValueError('different addressed prerequisites')
    if counts['query_driver']!=recorded[MIDDLE]['strict_query_driver'] or {k:n for k,n in counts.items() if k!='query_driver'}!=recorded[MIDDLE]['strict_addressed_prerequisites']:
        raise ValueError('different packet driver dependency')
    dest=w/'joined-final'
    entry=stage(dest,recorded)
    joined=measured.joint.private.cp.strict([*flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],w)
    run=sealed(w,v)
    neg=controls(w,v,entry)
    files=(Path(__file__).resolve(),GROUPS,ARTICLE,COUNTER,BOOT,VECTORS,RUN,Path(measured.__file__),Path(middle.__file__))
    return {'strict_prerequisites':counts,'strict_joined_application':joined,'semantic_controls':neg,
            'finite_examples':vectors(),'sealed_execution':run,'tools_sha256':recorded[MEASURED]['tools_sha256'],
            'parents_sha256':{str(p.relative_to(ROOT)):h for p,h in PINS.items()},
            'inputs_sha256':{str(p.relative_to(ROOT)):measured.sha(p) for p in files},
            'staged_join_sha256':measured.joint.staged_sources(dest/'measured')}


if __name__=='__main__':
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument('--verus',type=Path,default=os.environ.get('ZDR_VERUS'))
    args=cli.parse_args()
    if not args.verus:cli.error('source scripts/env.sh or pass --verus')
    with tempfile.TemporaryDirectory(prefix='conditioned-packet-') as temp:
        w=Path(temp);v=args.verus.resolve();parents(v)
        deps=measured.joint.dependencies(w,v);deps['query_driver']=middle.driver(w,v)
        result=finish(w,v,deps)
    print(json.dumps(result,indent=2,sort_keys=True))
