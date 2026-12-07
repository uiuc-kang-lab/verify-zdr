"""Check the selected cancelled-response path, public record contract and the original wipe article."""
import argparse
import json
import os
from pathlib import Path
import re
import resource
import runpy
import shutil
import subprocess
import sys
import tempfile

from bindings import bind, require

HERE = Path(__file__).resolve().parent
NATIVE = 'proof/native-client-buffer-wipe/evidence.json'
OWNERS = 'proof/client-buffer-lifetime/evidence.json'
PARENTS = {NATIVE:'dba43994a2fd3177fd436144aa1c79124bf8ef4b846ae47c63d875d6c957ea95',
           OWNERS:'814be09af095726f81c10f5671c442b69f23861f31e0238295d406cf28777ad0'}
EXPORTS = ('CANCEL_BODY','CANCEL_CONSTRUCTOR','CANCEL_GUARD','CANCEL_MAIN_BODY_CALL','CANCEL_MAIN_RELEASE_CALL',
           'CANCEL_MAIN_BOX_CALL','CANCEL_MAIN_OWNER_CALL','CANCEL_AUTHENTICATED_OWNER_DISPOSAL')


def replay_source(root,work,verus,pins,sha):
    require({k:sha((verus.parent/k).read_bytes()) for k in pins} == pins,'wrong Verus toolchain')
    records=(root/'tee/boundary/src/records.rs').read_text()
    begin=records.index('pub open spec fn response_valid(')
    pred=records[begin:records.index('\n}',begin)+2]
    source=(HERE/'cancel.rs').read_text().replace('PRODUCTION_RESPONSE_VALID',pred)
    effects=(root/'tee/boundary/src/effects.rs').read_text()
    require('code==final(plaintext)@[9]' in effects and
            'response_valid(final(plaintext)@.take(n as int),id@,session.approval().max_response as usize)' in effects,
            'wrong authenticated outcome')
    def invoke(text):
        path=work/'cancel.rs'
        path.write_text(text)
        return subprocess.run([verus,'--crate-type','lib','--no-cheating','--num-threads','1',
                               '--triggers-mode','silent',path],cwd=work,text=True,capture_output=True)
    result=invoke(source)
    require(result.returncode==0 and '1 verified, 0 errors' in result.stdout+result.stderr,'changed record proof')
    mutation=invoke(source.replace('returned_code==2,','returned_code==0,'))
    require(mutation.returncode!=0 and 'postcondition not satisfied' in mutation.stderr+mutation.stdout,'incorrect status control')
    return sha(pred.encode())


def kernel(root,hol,model,parent,work,env):
    # Run the original cold checker on a staged copy whose only appended lines
    # load this article, after the original 16 closed proofs and axiom check.
    tool_source=(root/'proof/native-client-buffer-wipe/check.py').read_text()
    require(tool_source.count('HERE = Path(__file__).resolve().parent')==1,'wrong native checker interface')
    stage=work/'article_source';stage.mkdir()
    (stage/'check.py').write_text(tool_source)
    original=(root/'proof/native-client-buffer-wipe/drop.ml').read_text()
    (stage/'drop.ml').write_text(original+'\n'+(HERE/'join.ml').read_text())
    driver=runpy.run_path(str(stage/'check.py'))
    return driver['run_kernel'](hol,model,parent['hol_core_sha256'],work,env)


def common(root,sha):
    previous={}
    for path,pin in PARENTS.items():
        data=(root/path).read_bytes();require(sha(data)==pin,'different parent '+path)
        previous[path]=json.loads(data)
    native=previous[NATIVE];owners=previous[OWNERS]
    require(native['images']==owners['images'] and native['parents_sha256'][OWNERS]==PARENTS[OWNERS],
            'different selected client')
    source_paths=('tee/src/channel.rs','tee/nitro/src/bin/client.rs','tee/nitro/src/protocol.rs',
                  'tee/src/memory.rs','tee/boundary/src/records.rs','tee/boundary/src/effects.rs',
                  'proof/native-client-buffer-wipe/drop.ml','proof/native-client-buffer-wipe/check.py',
                  'proof/native-client-buffer-wipe/binding.py')
    pins={p:sha((root/p).read_bytes()) for p in source_paths}
    for record in previous.values():
        for p in pins.keys() & record['inputs_sha256'].keys():
            require(record['inputs_sha256'][p]==pins[p],'wrong source '+p)
    pins.update({'proof/cancelled-client-response-wipe/'+f:sha((HERE/f).read_bytes())
                 for f in ('README.md','bindings.py','cancel.rs','check.py','join.ml')})
    return native,owners,pins


def result(root,sha,linked,pred,log):
    native,owners,pins=common(root,sha)
    first,marker,second=log.partition('ZDR_CLIENT_BUFFER_WIPE_COMPLETE')
    require(marker and second.rstrip().endswith('ZDR_CANCELLED_WIPE_COMPLETE'),'incomplete kernel')
    parent_exports=dict((name,sha(' '.join(s.split()).encode())) for name,s in
                        re.findall(r'^ZDR_THEOREM (\w+)\n(.*?)\nZDR_END$',first,re.M|re.S))
    require(parent_exports==native['statement_sha256'],'old wipe proof changed')
    parsed=re.findall(r'^ZDR_CANCEL (\w+)\n(.*?)\nZDR_END$',second,re.M|re.S)
    require(len(parsed)==len(EXPORTS) and set(n for n,_ in parsed)==set(EXPORTS) and
            all(s.startswith('|- ') for _,s in parsed),'invalid cancellation export')
    rejected=re.findall(r'^ZDR_CANCEL_REJECT (\w+)$',second,re.M)
    require(rejected==['wrong_drop_descriptor','eligible_output_path'],'incomplete native negative controls')
    return {'schema':'cancelled-client-response-wipe/v1','parents_sha256':PARENTS,'images':native['images'],
            'inputs_sha256':pins,'hol_core_sha256':native['hol_core_sha256'],'stock_arm_model_sha256':native['stock_arm_model_sha256'],
            'strict_tools_sha256':owners['tools_sha256'],'original_wipe_theorem_sha256':native['statement_sha256']['CLIENT_RESPONSE_COMPLETE'],
            'statement_sha256':{n:sha(' '.join(s.split()).encode()) for n,s in parsed},'linked':linked,
            'response_predicate_sha256':pred,'strict_record_lemmas':1,
            'semantic_controls':['complete_mistaken_for_cancelled',*rejected],'scope':{
                'entry':'main after returning request and encoded-body drop, with the same valid moved authenticated response',
                'authenticated_status':2,'exact_initialized_record_length':10,'body_length':0,
                'guard_reaches_stdout':False,'normal_return_of_error_helpers_required':True,
                'caller_descriptor':'X29 - 48','exit':'entry to __rust_dealloc with all capacity bytes zero',
                'ordinary_cancellation_status':True,'whole_authenticated_session_native_execution':None,
                'deallocator_return':None,'forced_termination_cleanup':None,'physical_disposal':None,
            }}


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('--root',type=Path,default=HERE.parents[1])
    for key in ('client','hol','model'):p.add_argument('--'+key,type=Path,required=True)
    p.add_argument('--verus',default=os.environ.get('ZDR_VERUS','verus'))
    p.add_argument('--write',action='store_true')
    a=p.parse_args();root=a.root.resolve()
    sys.path.insert(0,str(root/'proof/native-client-buffer-wipe'))
    from binding import sha
    native,owners,_=common(root,sha);raw=a.client.read_bytes()
    require(sha(raw)==native['images']['client'],'wrong complete client')
    resource.setrlimit(resource.RLIMIT_STACK,(-1,resource.getrlimit(resource.RLIMIT_STACK)[1]))
    with tempfile.TemporaryDirectory() as td:
        work=Path(td);env,linked=bind(root,raw,work)
        pred=replay_source(root,work,Path(shutil.which(a.verus) or a.verus).resolve(),owners['tools_sha256'],sha)
        log=kernel(root,a.hol.resolve(),a.model.resolve(),native,work,env)
        data=result(root,sha,linked,pred,log)
    path=HERE/'evidence.json'
    if a.write:path.write_text(json.dumps(data,sort_keys=True,indent=2)+'\n')
    else:require(data==json.loads(path.read_bytes()),'evidence replay differs')
    print(f"{len(EXPORTS)} native exports, 16 unchanged parent exports, one strict record lemma, 3 rejected controls")


if __name__=='__main__':
    main()
