"""Verify the total u128 public initializer and its existing two-arm stopped application."""
import argparse
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from rank_stage import HERE, PARENT, PIN, digest, extend, prerequisites, require

FILES = ('README.md','application.rs','check.py','lift_stability.rs','rank.rs','runner.rs','rank_stage.py')
CHANGES = (
    ('truncate_entropy','rank','let ticket=(draw % total as u128) as u32;',
     'let ticket=((draw as u32) % total) as u32;'),
    ('erase_prior','observe','driver.observe(prior,ticket,bits,rule)','driver.observe(Vec::new(),ticket,bits,rule)'),
    ('skip_literal_bytes','observe_bytes','literal_decoder::observe(driver,book,prior,rule,ticket,bits)',
     'literal_decoder::observe(driver,book,&[],rule,ticket,bits)'),
    ('erase_partial_block','residues','h==bulk*z+count(j,f)','h==bulk*z'),
    ('omit_native_loss','side','2*d+a*m+2*w*e)+2*a*w*j*(t-j)','2*d+a*m)+2*a*w*j*(t-j)'),
    ('assign_only_one_reference','calibrated','2*w*t*sim-n*t*(u+b)<=2*w*j*(t-j)',
     '2*w*t*sim-n*t*(u+u)<=2*w*j*(t-j)'),
)

def run(command, cwd):
    return subprocess.run(command,cwd=cwd,capture_output=True,text=True,timeout=600)

def finite():
    maximum = 0
    tests = 0
    for t in range(1,9):
        for n in range(1,32):
            j=n%t
            largest=0
            for mask in range(1<<t):
                accepted=mask.bit_count()
                actual=sum((mask>>(value%t))&1 for value in range(n))
                largest=max(largest,abs(t*actual-n*accepted))
                tests+=1
            require(largest==j*(t-j),'incorrect maximal finite test discrepancy')
            maximum=max(maximum,largest)
    return {'exhaustive_votes':tests,'small_mass_max':8,'small_entropy_space_max':31,
            'largest_unscaled_deviation':maximum}

def controls(entry,flags):
    source=entry.with_name('wide_rank.rs')
    original=source.read_text()
    out={}
    for name,function,before,after in CHANGES:
        require(original.count(before)==1,'ambiguous control '+name)
        source.write_text(original.replace(before,after))
        try:
            result=run([*flags,'--verify-only-module','total_rank','--verify-function','*'+function,entry],entry.parent)
        finally:
            source.write_text(original)
        log=result.stdout+result.stderr
        match=re.search(r'^error: (postcondition not satisfied|assertion failed|precondition not satisfied)',log,re.M)
        require(result.returncode!=0 and match and source.name+':' in log and
                re.search(r'verification results:: \d+ verified, [1-9]\d* errors?',log) and
                not re.search(r'error\[E|internal error|timed out|resource limit|no function',log),name+'\n'+log)
        out[name]={'function':'total_rank::'+function,'diagnostic':match[1]}
    return out

def summarize(root,original,counts,full_count,small_count,runtime,negatives):
    require(counts==original['strict_imports'],'different strict dependencies')
    require(full_count>original['strict_application'] and small_count>original['strict_executable'],
            'missing new application or executable obligations')
    return {
        'schema':'total-public-rank-v1','parents_sha256':{PARENT:PIN},
        'inputs_sha256':{'proof/total-public-rank/'+name:digest(HERE/name) for name in FILES},
        'images':original['images'],'game_sha256':original['game_sha256'],'tools_sha256':original['tools_sha256'],
        'strict_imports':counts,'strict_application':full_count,'strict_executable':small_count,
        'semantic_controls':negatives,'runtime':runtime,'finite_tests':finite(),
        'scope':{'entry':'total_rank::observe_bytes','application':'reader_application::wide_draw::application',
           'mass_max':2**32-1,'entropy_space':2**128,'uniform_draw_bits':128,
           'conditional_rank_error':'j*(T-j)/(T*N), j=N mod T','uniform_strict_bits':98,
           'zero_rejection_for_positive_mass':True,'preserves_original_stopping_rule':True,
           'two_arm_direct_guess_changed':False,'packet_middle_terms':1,
           'draw_independent_of_table_bits_and_private_inputs_required':True,
           'public_common_table_and_calibration_required':True,'deployment_entropy_or_time':None}}

def check(root,v,work):
    original,parent,rec=prerequisites(root,v)
    literal,_=parent.parents(root)
    sampler=literal.parents(root,v)[-1][1]
    strict=[sampler.ir.parent.prior.joint.dependencies(work,v),sampler.ir.parent.driver(work,v)]
    full,flags=parent.stage(root,work,v,rec,True)
    extend(full,original,True)
    nf=literal.positive(full,flags,False)
    small,light=parent.stage(root,work,v,rec,False)
    extend(small,original,False)
    ns=literal.positive(small,light,True)
    exe=work/'rank-fixture'
    result=run(['rustc','--edition=2021','--extern',f'full_socket={work}/libfull_socket.rlib','-L',
                f'dependency={v.parent}','-o',exe,HERE/'runner.rs'],work)
    require(result.returncode==0,result.stderr)
    result=run([exe],work)
    require(result.returncode==0,result.stderr)
    return summarize(root,original,strict,nf,ns,result.stdout.strip(),controls(small,light))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--sources',type=Path,default=HERE.parents[1])
    p.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'))
    p.add_argument('--check',action='store_true')
    a=p.parse_args()
    if not a.verus:p.error('source scripts/env.sh or supply --verus')
    with tempfile.TemporaryDirectory() as w:
        result=check(a.sources.resolve(),a.verus.resolve(),Path(w))
    if a.check:
        require(result==json.loads((HERE/'evidence.json').read_bytes()),'changed verification receipt')
    print(json.dumps(result,sort_keys=True,indent=2))
if __name__=='__main__':
    main()
