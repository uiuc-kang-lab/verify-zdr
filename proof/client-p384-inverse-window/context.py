"""Observe the configured order, RR, n0 and base conversions in two ordinary client groups."""
from pathlib import Path
import hashlib
import subprocess
import sys


def context_replay(args,root,work,data,client,n):
    sys.path.insert(0,str(root/'experiments/static-sha256'))
    from check_integration import native
    from check_primitive_vectors import build_linked_runner
    elf=native.elf
    rows,_=elf.machine.symbols(data)
    names=['EC_GROUP_new_by_curve_name','EC_GROUP_dup','EC_GROUP_free','BN_CTX_new','BN_CTX_free',
           'BN_new','BN_free','BN_bin2bn','BN_bn2binpad','bn_to_mont_fixed_top','write','__libc_start_main']
    entries={}
    for name in names:
        row,=[r for r in rows if r['symbol']==name]
        pc,size=row['address'],row['size']
        entries['libc_start' if name=='__libc_start_main' else name]=dict(symbol=name,pc=hex(pc),bytes=size,
            aliases=[s['symbol'] for s in rows if s['address']==pc and s['symbol']!=name],
            sha256=hashlib.sha256(elf._linked_data(data,pc,size,5)).hexdigest())
    work.mkdir()
    asm=work/'context.s'
    subprocess.run([args.clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
                    '-fno-asynchronous-unwind-tables','-S',str(Path(__file__).with_name('context.c')),'-o',str(asm)],check=True)
    startup,_=(root/'proof/client-p384/fixture.S').read_text().split('run_case:\n')
    image=build_linked_runner(args.elf,work,args.clang,args.lld,entries,startup+asm.read_text(),client)
    out=subprocess.run([args.qemu,str(image)],capture_output=True,check=True,timeout=60).stdout
    radix=1<<384
    def bn(value):return bytes([6,0])+value.to_bytes(48,'big')
    expected=bn(n)+bn(radix*radix%n)+((-pow(n,-1,1<<64))% (1<<64)).to_bytes(8,'little')
    expected+=b''.join(bn(((1<<(64*i))*radix)%n) for i in range(6))
    if out!=expected*2:raise ValueError('linked Montgomery context or conversion differs')
    return {'groups':['EC_GROUP_new_by_curve_name(715)','EC_GROUP_dup'],'input_top':[1,2,3,4,5,6],
            'output_top':6,'output_sign':0,'observations_sha256':hashlib.sha256(out).hexdigest()}
