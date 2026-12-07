"""Replay the fixed-top exponentiation control path for secp384r1 order inversion."""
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

from context import context_replay
from schedule import EXP, GATHER, MUL, NATIVE, LEAVES, ROM, Runner, disassemble, need

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
INVERSE=HERE.parent/'client-p384-inverse'
sys.path.insert(0,str(INVERSE))
from ordinary import replay
sys.path.insert(0,str(HERE.parent/'client-p384'))
from dispatch import CLIENT,N,REV,integration,selected


def sha(p):
    return hashlib.sha256(Path(p).read_bytes()).hexdigest()


def linked(data):
    elf=integration.native.elf
    rows,_=elf.machine.symbols(data)
    source={}
    for name in (*NATIVE,*LEAVES):
        row,=[r for r in rows if r['symbol']==name]
        pc,size=row['address'],row['size']
        source[name]=(pc,elf._linked_data(data,pc,size,5))
    return source,elf._linked_data(data,ROM,8,4)


def code(source):
    instructions={}
    for name in NATIVE:instructions.update(disassemble(*source[name]))
    return instructions


def controls(src,rom):
    changes=[
        ('incorrect_Montgomery_one',EXP,0x3a4cfc,0xaa0b03eb),
        ('multiply_table_base_twice',EXP,0x3a4e44,0xd100c3a2),
        ('select_wrong_gather_group',GATHER,0x3a5308,0x9a9f1084),
        ('omit_cross_limb_exponent_bits','bn_get_bits',0x3a51c8,0xaa0003e0),
        ('use_other_scratch_for_square',EXP,0x3a4ff0,0xd100c3a1),
        ('decode_to_wrong_destination',EXP,0x3a5158,0xaa1903e0),
        ('use_n0_as_modulus_pointer',MUL,0x3a8310,0xaa0403e3),
        ('set_product_top_to_zero',MUL,0x3a832c,0xb9000abf)]
    results={}
    for label,name,pc,word in changes:
        start,original=src[name];altered=bytearray(original)
        struct.pack_into('<I',altered,pc-start,word)
        variant={**src,name:(start,bytes(altered))}
        try:Runner(code(variant),variant,N,rom,0).verify()
        except ValueError as error:results[label]=str(error)
        else:raise ValueError('surviving control '+label)
    return results


def article(hol,work,digits):
    inventory=HERE.parent/'client-sha384/evidence.json'
    need(sha(inventory)=='0c79fc6f7fdc1aba146532240dd52d027f955c56abfd10ac9fecdb5321d01ddb','HOL inventory')
    for name,expected in json.loads(inventory.read_text())['upstream']['hol_light']['source_sha256'].items():
        need(sha(hol/name)==expected,'different HOL source '+name)
    curve=(hol/'EC/nistp384.ml').read_text()
    definition,=re.findall(r'let n_384 = new_definition .*?;;',curve)
    primality,=re.findall(r'let PRIME_N384 = time prove.*?;;',curve,re.S)
    need(f'n_384 = {N}`' in definition,'HOL order')
    driver=work/'driver.ml'
    driver.write_text('needs "Library/pocklington.ml";;\n'+definition+'\n'+primality+'\n')
    digits_def=('let p384_window_head = new_definition `p384_window_head = '+str(digits[0])+'`;;\n'
                +'let p384_window_digits = new_definition `p384_window_digits = ['
                +';'.join(map(str,digits[1:]))+']`;;\n')
    (work/'article.ml').write_text('open Hol_lib;; open Hol_loader;; open Order_lib;;\n'
             +(INVERSE/'inverse.ml').read_text()+'\n'+digits_def+(HERE/'window.ml').read_text())
    env={**os.environ,'HOLLIGHT_DIR':str(hol),'HOLLIGHT_USE_MODULE':'1'}
    def execute(command,cwd):
        proc=subprocess.run(command,cwd=cwd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,timeout=900)
        if proc.returncode:raise ValueError(proc.stdout[-2200:].decode(errors='replace'))
        return proc.stdout
    execute(['ocaml','./inline_load.ml',str(driver),str(work/'order_lib.ml')],hol)
    for unit in ('order_lib','article'):
        execute([str(hol/'hol.sh'),'compile',unit+'.ml','-I',str(work),'-w','-a'],work)
    execute([str(hol/'hol.sh'),'link','-I',str(work),'order_lib.cmx','article.cmx','-o','window_kernel'],work)
    out=execute([str(work/'window_kernel')],work)
    need(b'P384_ORDER_INVERSE_CLOSED' in out and b'P384_WINDOW_INVERSE_CLOSED' in out,'HOL proof missing')
    return hashlib.sha256(digits_def.encode()).hexdigest()


def verify(args):
    prior=INVERSE/'evidence.json'
    need(sha(prior)=='d91f4ebad7a471d4146266d43d1ebe5c998e5ad4fb950f4dbcbf239f6239d249','inverse predecessor')
    previous=json.loads(prior.read_text())
    data,_,_=selected(args.elf)
    src,rom=linked(data)
    need(sha_bytes(src[EXP][1])==previous['linked_functions'][EXP]['sha256'] and
         int(previous['exponent_hex'],16)==N-2 and previous['machine']['window_bits']==5,'different arithmetic cut')
    ops=code(src);result=Runner(ops,src,N,rom,0).verify()
    for offset in (16,32,48):need(Runner(ops,src,N,rom,offset).verify()==result,'stack alignment path')
    neg=controls(src,rom)
    with tempfile.TemporaryDirectory(prefix='inverse-window-') as tmp:
        work=Path(tmp)
        native=replay(args,ROOT,work,data,CLIENT,N)
        need(native==previous['native'],'ordinary end-to-end vectors')
        context=context_replay(args,ROOT,work/'context',data,CLIENT,N)
        certificate=article(args.hol.resolve(),work,result['digits'])
    inputs=[HERE/'check.py',HERE/'schedule.py',HERE/'window.ml',HERE/'context.py',HERE/'context.c',prior,INVERSE/'inverse.ml',INVERSE/'ordinary.py',INVERSE/'fixture.c',
            HERE.parent/'client-p384-import/machine.py',HERE.parent/'client-p384/dispatch.py',HERE.parent/'client-p384/fixture.S',
            HERE.parent/'client-sha384/evidence.json',ROOT/'experiments/static-sha256/check_integration.py',
            ROOT/'experiments/static-sha256/check_primitive_vectors.py',ROOT/'experiments/arm64-client/profiles.json']
    return {'schema':1,'client_sha256':CLIENT,'source_revision':REV,'exponent_hex':format(N-2,'096x'),
            'schedule':result,'stack_mod_64':[0,16,32,48],'independent_native_vectors':native,'native_context_and_short_base_conversions':context,
            'semantic_controls':neg,'hol_theorem':'P384_WINDOW_INVERSE','hol_digit_definitions_sha256':certificate,
            'remaining_arithmetic_contracts':['bn_to_mont_fixed_top','bn_mul_mont, six-word alias-safe success','bn_from_mont_fixed_top'],
            'linked_functions':{k:{'address':hex(pc),'bytes':len(b),'sha256':sha_bytes(b)} for k,(pc,b) in src.items()},
            'inputs_sha256':{str(p.relative_to(ROOT)):sha(p) for p in inputs}}


def sha_bytes(b):return hashlib.sha256(b).hexdigest()


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('elf',type=Path);parser.add_argument('--hol',type=Path,required=True)
    parser.add_argument('--clang',default='clang');parser.add_argument('--lld',default='ld.lld')
    parser.add_argument('--qemu',default='qemu-aarch64')
    print(json.dumps(verify(parser.parse_args()),indent=2,sort_keys=True))
