"""Check the consumer with a six-word input and arbitrary leading zero words."""
import hashlib
import json
import subprocess
import sys
from pathlib import Path


def require(ok, message):
    if not ok:
        raise ValueError(message)


def fixture(driver, args, here, work, entries):
    from check_primitive_vectors import build_linked_runner
    data = args.elf.read_bytes()
    image = driver.integration.native.elf
    symbols = image.machine.symbols(data)[0]
    names = ('EC_GROUP_new_by_curve_name','EC_GROUP_get0_order','EC_GROUP_free',
             'BN_CTX_new','BN_CTX_start','BN_CTX_get','BN_CTX_end','BN_CTX_free',
             'BN_bin2bn','BN_bn2binpad','BN_free','BN_mod_mul','ossl_ec_group_do_inverse_ord',
             'read','write','__libc_start_main')
    actual = {}
    for name in names:
        rec, = [r for r in symbols if r['symbol'] == name]
        pc, size = rec['address'], rec['size']
        actual[name if name != '__libc_start_main' else 'libc_start'] = dict(
            symbol=name, pc=hex(pc), bytes=size,
            sha256=hashlib.sha256(image._linked_data(data,pc,size,5)).hexdigest(),
            aliases=[r['symbol'] for r in symbols if r['address']==pc and r['symbol']!=name])
        if name in entries:
            require(entries[name]['pc']==hex(pc),'fixture disagrees with lifted code')
    template=(args.source/'proof/client-p384/fixture.S').read_text().split('run_case:\n',1)[0]
    subprocess.run([args.clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
                    '-fno-vectorize','-fno-slp-vectorize','-fno-asynchronous-unwind-tables','-S',
                    here/'public.c','-o',work/'driver.s'],check=True)
    runner=build_linked_runner(args.elf,work,args.clang,args.lld,actual,
                               template+(work/'driver.s').read_text(),driver.CLIENT)
    n=driver.N
    cases=[]
    for width in range(1,7):
        for w in (1<<(64*(width-1)), (1<<(64*width))-1 if width<6 else n-1):
            r=1+(w*31337)%(n-1)
            for e in (0,1,(1<<384)-1):
                cases.append((pow(w,-1,n),r,e,w))
    wire=b''.join(x.to_bytes(48,'big') for s,r,e,w in cases for x in (s,r,e))
    profiles={}
    for cpu in ('cortex-a53','max'):
        p=subprocess.run([args.qemu,'-cpu',cpu,runner],input=wire,capture_output=True,timeout=180)
        require(p.returncode==0 and not p.stderr and len(p.stdout)==200*len(cases),'original native test returned early')
        for i,(s,r,e,w) in enumerate(cases):
            for j,num in enumerate((w,w,e*w%n,r*w%n)):
                start=200*i+50*j
                rec=p.stdout[start:start+50]
                top=6 if j<2 else (num.bit_length()+63)//64
                require((rec[0],rec[1],int.from_bytes(rec[2:],'big'))==(top,0,num),
                        f'physical top, sign or value: case={i} record={j} observed_top={rec[0]} expected={top}')
        profiles[cpu]=hashlib.sha256(p.stdout).hexdigest()
    return dict(cases=len(cases),profiles_sha256=profiles,inputs_sha256=hashlib.sha256(wire).hexdigest())


def checked_products(driver, solver, code, entries, order):
    from types import FunctionType
    import layout
    import words
    sites = driver.binding.callback(code, entries)
    require(sites==['0x3cbc38','0x3cbc54'],'unexpected scalar product sites')
    norm=layout.normalize(solver,code,int(entries['bn_correct_top']['pc'],16))
    require(norm==91,'physical normalization proof did not cover every leading-zero count')
    # The immutable product parent proves the six-word MUL/UMULH row and frame.
    for add in (False,True):
        words.polynomial(solver,6,add)
    driver.binding.algebra(solver)
    # Refine the first concolic representative of each *unconstrained* symbolic
    # word to its selected padding shape. Its SMT name and value are independent.
    # The original outer proof rejects any remaining digit-dependent branch.
    routes=0
    for significant in range(1,7):
        class Padded(layout.LayoutMachine):
            def store(self, address, value):
                if isinstance(value.symbol,str) and value.symbol in {f'w{i}' for i in range(significant,6)}:
                    value=layout.Value(0,64,value.symbol)
                return super().store(address,value)
        original=layout.layout
        run=FunctionType(original.__code__,original.__globals__|{'LayoutMachine':Padded},
                         original.__name__,original.__defaults__,original.__closure__)
        for width in range(7):
            for alias in (False,True):
                result=run(solver,code,entries,order,width,6,alias)
                require(result=={'word_rows':width,'division_calls':1},'wrong padded product layout')
                routes+=1
            factors=['(declare-const a Int)','(declare-const w Int)']
            if width==0:
                formula='(= (* a w) 0)'
                widths=['(= a 0)']
            else:
                radix=1<<64
                widths=[f'(and (<= {radix**(width-1)} a) (< a {radix**width}))',
                        f'(and (<= {radix**(significant-1)} w) (< w {radix**significant}))']
                formula=f'(and (<= {radix**(width+significant-2)} (* a w)) (< (* a w) {radix**(width+significant)}))'
            words.solve(solver,'QF_NIA',factors,widths,formula)
    return dict(native_sites=sites,point_mul='0x3cbc84',physical_inverse_top=6,
                significant_inverse_words=list(range(1,7)),other_factor_words=list(range(7)),
                product_layouts=routes,normalization_classes=norm,first_destination_aliases_inverse=False,
                second_destination_aliases_inverse=True)


def controls(driver, solver, code, entries):
    """Instruction substitutions, checked before the native helper call."""
    changed={}
    for name,pc,expected,replacement in (
            ('digest_reads_u1_for_inverse',0x3cbc2c,('mov','x2, x26'),('mov','x2, x22')),
            ('signature_reads_previous_product',0x3cbc48,('mov','x2, x26'),('mov','x2, x22')),
            ('signature_does_not_overwrite_inverse',0x3cbc44,('mov','x0, x26'),('mov','x0, x22'))):
        require(code[pc]==expected,'original instruction mismatch')
        try:
            driver.binding.callback(code|{pc:replacement},entries)
        except ValueError as error:
            require(str(error)=='callback product objects differ','unrelated control failure')
            changed[name]=hex(pc)
        else:
            raise ValueError('mutant accepted: '+name)
    from words import solve
    solve(solver,'QF_LIA',['(declare-const w Int)'],['(= w 1)'],f'(<= {1<<320} w)','sat')
    changed['fixed_top_implies_nonzero_high_word']='SAT with inverse value 1'
    return changed


def main():
    import argparse
    from unittest.mock import patch
    p=argparse.ArgumentParser()
    for key in ('source','elf','solver','clang','lld','qemu','work'):
        p.add_argument('--'+key,required=True,type=Path)
    a=p.parse_args()
    sys.path.insert(0,str(a.source/'proof/client-p384-mont-decode'))
    import check_decode as decode
    driver=decode.base
    n=driver.N
    names=tuple(dict.fromkeys([*decode.SYMBOLS,*driver.FUNCS]))
    with patch.object(driver,'FUNCS',names):
        entries,code=driver.linked(a.elf)
    pcs={k:int(v['pc'],16) for k,v in entries.items()}
    from mont_algebra import composition,handoffs
    rinv=composition(a.solver,n)
    rr=handoffs(a.solver,n)
    require(rinv==pow(1<<384,-1,n) and rr==pow(2,768,n),'wrong Montgomery constants')
    decode.math.global_result(a.solver,n)
    decode.math.physical_composition(a.solver,n)
    for carry,borrow in ((0,0),(0,1),(1,1)):
        for out in (decode.OD,decode.WD-128):
            require(out+48<=decode.WD or out>=decode.WD+96,'overlapping digit arrays')
            decode.paths.tail(a.solver,code,pcs,n,carry,borrow,out)
    decode.paths.wrapper(code,pcs,'bn_from_mont_fixed_top',False,'success')
    consumer=checked_products(driver,a.solver,code,entries,n)
    tests=controls(driver,a.solver,code,entries)
    observations=fixture(driver,a,Path(__file__).resolve().parent,a.work,entries)
    inputs={}
    for module in tuple(sys.modules.values()):
        src=getattr(module,'__file__',None)
        if src and src.endswith('.py') and Path(src).resolve().is_relative_to(a.source.resolve()):
            path=Path(src).resolve()
            inputs[str(path.relative_to(a.source.resolve()))]=hashlib.sha256(path.read_bytes()).hexdigest()
    bins={k:driver.sha(v) for k,v in dict(clang=a.clang,lld=a.lld,qemu=a.qemu,
                     solver=a.solver,capstone=Path(driver.capstone._cs._name)).items()}
    print(json.dumps(dict(consumer=consumer,observations=observations,controls=tests,inputs=inputs,
                          tools=bins,radix_inverse=hex(rinv),rr=hex(rr)),sort_keys=True))


if __name__=='__main__':
    main()
