"""Check resource projections, leaf sensitivities, the target inequality and two pricing examples."""
import argparse
from hashlib import sha256
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
from cases import vectors
from risk_calls import read,require,evaluate

HERE=Path(__file__).resolve().parent
LEAF='proof/packet-resource-frontier'
APPLICATION='proof/issuer-packet-application-bound/evidence.json'
TIME='proof/noise-packets/packet_runtime_envelope_evidence.json'
CARRIER='proof/noise-packets/packet_hash_carrier_evidence.json'
METER='proof/packet-schedule-resources/evidence.json'
PINS={APPLICATION:'ff6a0946417dcdedeabf57fc55a46ab73cece210a1b55745d71549a1eb4cb66e',
      TIME:'099f56901acae105ddd9e096bde60679c12b750ff4efe5b3620f3d2b33d5f2bb',
      CARRIER:'b5a821e13ec889b0ce2cda568994f7a41daeecbaf5754bb96e527b008c681a7b',
      METER:'f2974010dea5d7cc624f474fe8049308ac7521707b442c38eae26e086bc5a468'}
GAME='9027c2584ff9a1e7f012b659d84ab288f9209d18fc4bfc82f19a4eaf64931215'
CONTROLS={
    'ignore_dummy_positive_support':('individual','let b=peak(pushforward(xs,r),count);','let b=0nat;'),
    'discard_distinct_call_repetitions':('slope','exposure(ts.drop_last(),q,i)+if t.leaf==i','0nat+if t.leaf==i'),
    'treat_next_ticket_as_free':('threshold','w*n<(k+1)*d','w*n<=(k+1)*d'),
    'allow_unscaled_application_goal':('application_target','let target=(2*a*b*w)*num;','let target=(4*a*b*w)*num;'),
}
def digest(p):return sha256(p.read_bytes()).hexdigest()
def parents(root,v):
    receipts={}
    for name,pin in PINS.items():
        p=root/name;require(digest(p)==pin,'different parent '+name);rec=receipts[name]=read(p)
        for k,h in rec['inputs_sha256'].items():require(digest(root/k)==h,'changed input '+k)
        for k,h in rec['tools_sha256'].items():require(digest(v.parent/k)==h,'changed verifier '+k)
    require(receipts[APPLICATION]['selected_game_sha256']==receipts[TIME]['game_sha256']==receipts[CARRIER]['game_sha256']
            ==receipts[METER]['game_sha256']==GAME,'resource and application game mismatch')
    return receipts
def loader(root):
    path=(root/APPLICATION).with_name('check.py')
    spec=importlib.util.spec_from_file_location('selected_joint_issuer_packet',path);p=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(p);return p
def stage(root,w,v,record,parent,components):
    e=parent.stage(root,w,v,parent.pins(root,v),*components)
    require(digest(e)==record['staged_entry_sha256'],'different issuer/packet experiment')
    shutil.copyfile(HERE/'resource.rs',e.with_name('resource.rs'))
    with e.open('a') as f:f.write('\ninclude!("resource.rs");\n')
    return e
def full(w,v,entry,s):
    p=subprocess.run([*s.ir.flags(w,v),'--no-cheating','--compile','--out-dir',w,entry],cwd=w,text=True,
                     stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=720)
    m=re.search(r'^verification results:: (\d+) verified, 0 errors$',p.stdout,re.M)
    require(p.returncode==0 and m and 'partial verification' not in p.stdout,p.stdout)
    return int(m[1])
def mutations(w,v,e,s):
    p=e.with_name('resource.rs');source=p.read_text();results={}
    for name,(fn,b,a) in CONTROLS.items():
        require(source.count(b)==1,'ambiguous mutation '+name);p.write_text(source.replace(b,a))
        try:
            r=subprocess.run([*s.ir.flags(w,v),'--verify-only-module','packet_resource_frontier','--verify-function','*'+fn,e],
                             text=True,cwd=w,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=260)
        finally:p.write_text(source)
        m=re.search(r'^error: (assertion failed|precondition not satisfied|postcondition not satisfied)\n\s*--> [^\n]+/resource.rs:',r.stdout,re.M)
        require(r.returncode and m and re.search(r'verification results:: \d+ verified, [1-9]\d* error',r.stdout)
                and not re.search(r'timeout|timed out|resource limit|error\[E|internal error',r.stdout,re.I),name+'\n'+r.stdout)
        results[name]={"theorem":"packet_resource_frontier::"+fn,"diagnostic":m[1]};print('rejected',name,file=sys.stderr,flush=True)
    return results
def host(w,v):
    with tempfile.TemporaryDirectory(prefix='cost-fixture-',dir=os.getenv('ZDR_EXEC_TMP','/tmp')) as d:
        exe=Path(d)/'capture'
        cmd=['rustc','--edition=2021','-C','opt-level=s','-C','strip=symbols','-L',f'dependency={w}','-L',f'dependency={v.parent}',
            '--extern',f'middle_packet_reduction={w}/libmulti_context_setup.rlib','--extern',f'query_driver={w}/libquery_driver.rlib',
            HERE/'capture.rs','-o',exe]
        subprocess.run(cmd,cwd=w,check=True);return subprocess.check_output([exe],text=True).splitlines()
def finish(root,w,v,rec,entry,s,count,dependencies,query):
    require(dependencies==rec[APPLICATION]['strict_prerequisites'] and query==rec[APPLICATION]['strict_query_driver'],'different strict dependencies')
    require(count>rec[APPLICATION]['strict_join'],'no new resource proof')
    h=host(w,v);worked,errors=vectors(root,h)
    example=evaluate(read(HERE/'metered-example.json'),root)
    require(example['common_unresolved_risk_strict_upper']==worked['metered_traffic']['each_unknown_strict_upper'],'different standalone example')
    return {'schema':'packet-resource-frontier-v1','source_revision':'0d634b4463c679da9f5fca9846f1905afc00607e',
        'selected_game_sha256':GAME,'application_sha256':PINS[APPLICATION],'parents_sha256':PINS,
        'inputs_sha256':{LEAF+'/'+n:digest(HERE/n) for n in ('check.py','resource.rs','risk_calls.py','cases.py','capture.rs','metered-example.json','README.md')},
        'tools_sha256':rec[APPLICATION]['tools_sha256'],'staged_entry_sha256':digest(entry),'strict_join':count,
        'strict_prerequisites':dependencies,'strict_query_driver':query,'semantic_controls':mutations(w,v,entry,s),'input_controls':errors,
        'worked':worked,'scope':{'positive_game_support_or_proved_caps':True,'populations':['real fixed-bit game','dummy fixed-bit game'],
           'original_port_counts':7,'replication_counts':3,'signed_probability_calls':38,'outer_terms':45,'time_aliases':35,
           'signed_orientations':['ordinary','complement'],'middle_terms':1,'deployed_complete_laws':None,
           'production_primitive_estimates':None,'deployed_time_and_size_caps':None,
           'required_primitive_families':['P_enc','P_encctxt','P_hash','Pprf','pPRF_ODH'],
           'known_game_values':['Pcoll1rand=2^-251','Pcoll2rand=2^-251','1/|hashoutput_t|=2^-256']}}
def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument('--sources',type=Path,default=HERE.parents[1])
    p.add_argument('--verus',type=Path,default=os.getenv('ZDR_VERUS'));p.add_argument('--check',action='store_true')
    a=p.parse_args()
    if not a.verus:p.error('source scripts/env.sh or pass --verus')
    root=a.sources.resolve();v=a.verus.resolve();rec=parents(root,v);parent=loader(root);comp=parent.components(root);s=comp[1]
    with tempfile.TemporaryDirectory(prefix='packet-resource-') as tmp:
        w=Path(tmp);deps=s.ir.parent.prior.joint.dependencies(w,v);driver=s.ir.parent.driver(w,v)
        entry=stage(root,w/'join',v,rec[APPLICATION],parent,comp);count=full(w,v,entry,s)
        result=finish(root,w,v,rec,entry,s,count,deps,driver)
    data=(json.dumps(result,indent=2,sort_keys=True)+'\n').encode()
    if a.check:require(data==(HERE/'evidence.json').read_bytes(),'frozen receipt differs');print('Verified '+sha256(data).hexdigest())
    else:sys.stdout.buffer.write(data)
if __name__=='__main__':main()
