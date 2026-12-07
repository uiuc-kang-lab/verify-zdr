"""Verify the selected secp384r1 order-inverse wrapper and the Fermat inverse identity."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile
from ordinary import replay
from routing import INV, EXP, NAMES, SETUP, controls, require, run, setup

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PRIOR=HERE.parent/'client-p384'
sys.path.insert(0,str(PRIOR))
from dispatch import CLIENT, GROUP_METHOD, N, REV, bl, integration, relro, selected, static_bindings, words
from equation import equation
from scalars import routines


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def linked(data):
    rows,_=integration.native.elf.machine.symbols(data)
    src={}
    for name in (*NAMES,*SETUP):
        row,=[r for r in rows if r['symbol']==name]
        pc,size=row['address'],row['size']
        src[name]=(pc,integration.native.elf._linked_data(data,pc,size,5))
    return src


def algebra(hol,work):
    inventory_path=HERE.parent/'client-sha384/evidence.json'
    require(sha(inventory_path)=='0c79fc6f7fdc1aba146532240dd52d027f955c56abfd10ac9fecdb5321d01ddb','HOL source inventory')
    inventory=json.loads(inventory_path.read_text())['upstream']['hol_light']['source_sha256']
    for path,expected in inventory.items():
        require(sha(hol/path)==expected,'different HOL Light source: '+path)
    source=hol/'EC/nistp384.ml'
    upstream=source.read_text()
    definition,=re.findall(r'let n_384 = new_definition .*?;;',upstream)
    primality,=re.findall(r'let PRIME_N384 = time prove.*?;;',upstream,re.S)
    require(f'n_384 = {N}`' in definition,'different HOL and linked group order')
    driver=work/'driver.ml'
    driver.write_text('needs "Library/pocklington.ml";;\n'+definition+'\n'+primality+'\n')
    library=work/'order_lib.ml'
    article=work/'article.ml'
    article.write_text('open Hol_lib;; open Hol_loader;; open Order_lib;;\n'+(HERE/'inverse.ml').read_text())
    env={**os.environ,'HOLLIGHT_DIR':str(hol),'HOLLIGHT_USE_MODULE':'1'}
    def execute(command,cwd):
        proc=subprocess.run(command,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=900)
        if proc.returncode:raise ValueError(proc.stdout[-2000:].decode(errors='replace'))
        return proc.stdout
    execute(['ocaml','./inline_load.ml',str(driver),str(library)],hol)
    for unit in ['order_lib','article']:
        execute([str(hol/'hol.sh'),'compile',unit+'.ml','-I',str(work),'-w','-a'],work)
    execute([str(hol/'hol.sh'),'link','-I',str(work),'order_lib.cmx','article.cmx','-o','order_kernel'],work)
    output=execute([str(work/'order_kernel')],work)
    require(b'P384_ORDER_INVERSE_CLOSED' in output,'missing closed HOL conclusion')
    return {name:sha(hol/name) for name in ['EC/nistp384.ml','Library/pocklington.ml','Library/prime.ml','arith.ml']}


def verify(args):
    data,_,images=selected(args.elf)
    static_bindings(data,images)
    src=linked(data)
    override,=struct.unpack('<Q',relro(data,GROUP_METHOD+400,8))
    require(override==0,'group method selects a different implementation')
    body=images['ossl_ecdsa_simple_verify_sig']
    words(body,0x3cbba4,'f9400682 aa1503e0 aa1a03e1 aa1303e3')
    bl(body,0x3cbbb4,src[INV][0])
    paths=equation(routines(data))
    frozen={HERE.parent/'client-p384-import/evidence.json':'3dae8fc081ab686233e295532df5b682a4a5246256472926ee568cb638c7733c',
            HERE.parent/'client-p384-order/evidence.json':'155e81afa8796e3cc5410f3ca2d7dd6985ec4d0ba5eb7dce312ca79b80a67882'}
    for path,expected in frozen.items():require(sha(path)==expected,'changed predecessor '+path.name)
    stat=run(src,N,override)
    stat['mont_context_setup_instructions']=setup(src)
    stat['mont_context_setup_paths']=8
    neg=controls(src,N,override)
    with tempfile.TemporaryDirectory(prefix='order-inverse-') as tmp:
        work=Path(tmp)
        native=replay(args,ROOT,work,data,CLIENT,N)
        hol=algebra(args.hol.resolve(),work)
    files=[Path(__file__),HERE/'routing.py',HERE/'ordinary.py',HERE/'fixture.c',HERE/'inverse.ml',
           PRIOR/'scalar-evidence.json',PRIOR/'evidence.json',PRIOR/'dispatch.py',PRIOR/'scalars.py',PRIOR/'equation.py',PRIOR/'fixture.S',
           HERE.parent/'client-sha384/evidence.json',HERE.parent/'client-p384-import/machine.py',HERE.parent/'client-p384-import/evidence.json',
           ROOT/'experiments/arm64-client/profiles.json',ROOT/'experiments/static-sha256/check_integration.py',
           ROOT/'experiments/static-sha256/check_primitive_vectors.py']
    return {'schema':1,'client_sha256':CLIENT,'source_revision':REV,'group_method':hex(GROUP_METHOD),
            'inverse_method_slot':400,'method_value':override,'inverse_caller':'0x3cbbb4',
            'exponentiation_call':'0x3c7be8','exponent_hex':format(N-2,'096x'),'order_hex':format(N,'096x'),
            'predecessors_sha256':{str(p.relative_to(ROOT)):s for p,s in frozen.items()},'callback_paths':paths,'machine':stat,'semantic_controls':neg,'native':native,
            'hol_light_source_sha256':hol,'closed_hol_theorem':'P384_FERMAT_INVERSE',
            'remaining_arithmetic_contract':'bn_mod_exp_mont_fixed_top returns base^exponent mod order on success',
            'linked_functions':{k:{'address':hex(pc),'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest()}
                                for k,(pc,b) in src.items()},
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in files}}


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf',type=Path)
    parser.add_argument('--hol',type=Path,required=True)
    parser.add_argument('--clang',default='clang');parser.add_argument('--lld',default='ld.lld')
    parser.add_argument('--qemu',default='qemu-aarch64')
    print(json.dumps(verify(parser.parse_args()),indent=2,sort_keys=True))
