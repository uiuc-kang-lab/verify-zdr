"""Replay both selected client destructor entry theorems in the stock ARM model."""
import argparse
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import tempfile

from binding import CALLS, bind, require, sha


HERE = Path(__file__).resolve().parent
PARENTS = {
    'proof/client-buffer-lifetime/evidence.json': '814be09af095726f81c10f5671c442b69f23861f31e0238295d406cf28777ad0',
    'proof/native-encoder-access/evidence.json': '93fb75a9e53f41a6e8146fb5082c700e614bdb95921f9948042969c32b1d220d',
}
CORE = {
    'hol_lib.a': '02fbab3702527d981840dc67170ae1e8689942962d03a9c1cf2d87af9f38322b',
    'hol_lib.cmi': 'b7f42e9f86d628c2e83aa6ebdd0e5b111245e8b3c040fd7ec0c5876819c07d98',
    'hol_lib.cmxa': '47a7a1e89d41834fe90cbfe85d04a85329e82d896922079883ea4df70b79e599',
}
MODEL = 'b8957eaeaa8b90df3659253f62bac7c48f056cfa118cf5195fc81c65bbeeba44'
SOURCES = ('proof/machine/check.py','proof/compiler-pilot/check.py','tee/nitro/src/bin/client.rs',
           'tee/nitro/src/protocol.rs','tee/src/memory.rs','tee/src/channel.rs','tee/Cargo.lock')
EXPORTS = ('CLIENT_WIPE_PREFIX','CLIENT_INITIALIZED_PASS','CLIENT_CAPACITY_PASS','CLIENT_DROP_LOAD',
           'CLIENT_DROP_RESET','CLIENT_EXACT_STORE','CLIENT_VEC_HANDOFF','CLIENT_RESPONSE_HANDOFF',
           'CLIENT_VEC_COMPLETE','CLIENT_RESPONSE_COMPLETE')


def run_kernel(hol, model, core, work, material):
    for name,pin in core.items():
        require(sha((hol/name).read_bytes())==pin,'unexpected HOL core '+name)
    env = os.environ | material | {'HOLLIGHT_DIR':str(hol),'HOLDIR':str(hol),'HOLLIGHT_USE_MODULE':'1'}
    for k in ('HOLLIGHT_LOAD_PATH','HOLLIGHT_DIR_PREFIX','OCAMLPATH','OCAMLINIT','OCAMLPARAM','OCAMLLIB'):
        env.pop(k,None)
    def run(label,command,cwd):
        log=work/(label+'.log')
        with log.open('w') as output:
            p=subprocess.run(command,cwd=cwd,env=env,text=True,stdout=output,stderr=subprocess.STDOUT,timeout=1200)
        require(p.returncode==0,label+' failed: '+log.read_text()[-1800:])
    (work/'model_source.ml').write_text('loadt "arm/proofs/base.ml";;\n')
    run('inline',['ocaml',hol/'inline_load.ml',work/'model_source.ml',work/'arm_base.ml'],model)
    program=(work/'arm_base.ml').read_text()
    begin=program.index(f'(* {model}/arm/proofs/base.ml *)')
    marker='("base.ml", Bytes.to_string digest)::!loaded_files;;\n'
    end=program.index(marker,program.index('let ARM_MK_EXEC_RULE',begin))+len(marker)
    stock=program[begin:end].replace(str(model)+'/','$S2N/').replace(str(hol)+'/','$HOL/')
    require(sha(stock.encode())==MODEL,'different stock ARM semantics')
    src=(HERE/'drop.ml').read_text()
    dep='needs "arm/proofs/base.ml";;'
    require(src.count(dep)==1,'wrong article import')
    (work/'article.ml').write_text('open Hol_lib;; open Arm_base;;\n'+src.replace(dep,''))
    run('base',[hol/'hol.sh','compile','arm_base.ml','-w','-a'],work)
    run('article',[hol/'hol.sh','compile','article.ml','-I','.','-w','-a'],work)
    run('link',['ocamlfind','ocamlopt','-package','zarith,unix','-linkpkg','-I',hol,
                'hol_lib.cmxa','arm_base.cmx','article.cmx','-o','proof.native'],work)
    run('kernel',[work/'proof.native'],model)
    return (work/'kernel.log').read_text()


def inventory(log):
    require(log.rstrip().endswith('ZDR_CLIENT_BUFFER_WIPE_COMPLETE'),'kernel did not finish checking axioms')
    exports=re.findall(r'^ZDR_THEOREM (\w+)\n(.*?)\nZDR_END$',log,re.M|re.S)
    wanted=set(EXPORTS)|{'CLIENT_CALL_'+name.upper() for name in CALLS}
    require(len(exports)==len(wanted) and {name for name,_ in exports}==wanted,'incomplete or duplicate export')
    require(all(s.startswith('|- ') for _,s in exports),'non-closed export')
    controls=re.findall(r'^ZDR_REJECT (\w+)$',log,re.M)
    require(controls==['nonzero_store','past_deallocator_entry'],'missing changed postcondition rejection')
    return {name:sha(' '.join(s.split()).encode()) for name,s in exports},controls


def inputs(root):
    records=[]
    for name,pin in PARENTS.items():
        raw=(root/name).read_bytes()
        require(sha(raw)==pin,'wrong parent '+name)
        records.append(json.loads(raw))
    lifetime,encoder=records
    require(lifetime['images']==encoder['images'],'published reference mismatch')
    pins={p:sha((root/p).read_bytes()) for p in SOURCES}
    for p in pins.keys() & lifetime['inputs_sha256'].keys():
        require(pins[p]==lifetime['inputs_sha256'][p],'changed source '+p)
    pins.update({'proof/native-client-buffer-wipe/'+p:sha((HERE/p).read_bytes())
                 for p in ('README.md','drop.ml','binding.py','check.py')})
    return lifetime['images'],CORE,pins


def evidence(root,images,core,pins,linked,log):
    statements,controls=inventory(log)
    return {'schema':'native-client-buffer-wipe/v1','parents_sha256':PARENTS,'images':images,'inputs_sha256':pins,
            'hol_core_sha256':core,'stock_arm_model_sha256':MODEL,'statement_sha256':statements,
            'negative_postconditions':controls,'linked':linked,'scope':{
                'valid_descriptor_required':True,'disjoint_code_descriptor_and_allocation':True,
                'domain':'0 <= initialized length <= capacity < 2^63; allocation end below 2^64',
                'first_pass':'initialized length bytes','second_pass':'all capacity bytes after clearing length',
                'ordinary_destructor_whole_entry':True,'positive_capacity_cut':'entry to __rust_dealloc',
                'zero_capacity_cut':'original caller link','direct_call_transfers':6,
                'runtime_reachability_and_valid_descriptor_at_each_call':None,
                'inlined_protocol_cleanup':None,'deallocator_behavior':None,'cleanup_after_nonreturn':None,
                'physical_disposal':None,'hardware_memory_barrier_claim':False,
            }}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--root',type=Path,default=HERE.parents[1])
    parser.add_argument('--client',type=Path,required=True)
    parser.add_argument('--hol',type=Path,required=True)
    parser.add_argument('--model',type=Path,required=True)
    parser.add_argument('--write',action='store_true')
    args=parser.parse_args()
    root=args.root.resolve()
    images,core,pins=inputs(root)
    raw=args.client.read_bytes()
    require(sha(raw)==images['client'],'different full client executable')
    resource.setrlimit(resource.RLIMIT_STACK,(-1,resource.getrlimit(resource.RLIMIT_STACK)[1]))
    with tempfile.TemporaryDirectory(prefix='native-client-wipe-') as td:
        work=Path(td).resolve()
        material,linked=bind(root,raw,work)
        log=run_kernel(args.hol.resolve(),args.model.resolve(),core,work,material)
    result=evidence(root,images,core,pins,linked,log)
    output=HERE/'evidence.json'
    if args.write:
        output.write_text(json.dumps(result,indent=2,sort_keys=True)+'\n')
    else:
        require(json.loads(output.read_bytes())==result,'frozen proof evidence differs')
    print(f"{len(result['statement_sha256'])} closed HOL theorems, 2 destructor entries, "
          f"{len(linked['direct_calls'])} direct calls, {len(result['negative_postconditions'])} rejected postconditions")


if __name__=='__main__':
    main()
