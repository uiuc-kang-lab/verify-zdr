"""Link the frozen unmodified client; compare ordinary public scalars with Euclidean inverses."""
from pathlib import Path
import hashlib
import subprocess
import sys


def replay(args, root, work, data, client, n):
    sys.path.insert(0,str(root/'experiments/static-sha256'))
    import check_integration
    import check_primitive_vectors
    elf=check_integration.native.elf
    rows,_=elf.machine.symbols(data)
    names=['EC_GROUP_new_by_curve_name','EC_GROUP_free','BN_CTX_new','BN_CTX_free','BN_new','BN_free',
           'BN_bin2bn','BN_bn2binpad','ossl_ec_group_do_inverse_ord','read','write','__libc_start_main']
    entries={}
    for name in names:
        row,=[r for r in rows if r['symbol']==name]
        pc,size=row['address'],row['size']
        entries['libc_start' if name=='__libc_start_main' else name]=dict(symbol=name,pc=hex(pc),bytes=size,
            aliases=[s['symbol'] for s in rows if s['address']==pc and s['symbol']!=name],
            sha256=hashlib.sha256(elf._linked_data(data,pc,size,5)).hexdigest())
    asm=work/'fixture.s'
    subprocess.run([args.clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
                    '-fno-asynchronous-unwind-tables','-S',str(Path(__file__).with_name('fixture.c')),'-o',str(asm)],check=True)
    startup,unused=(root/'proof/client-p384/fixture.S').read_text().split('run_case:\n')
    runner=check_primitive_vectors.build_linked_runner(args.elf,work,args.clang,args.lld,entries,startup+asm.read_text(),client)
    cases=[1,2,3,n-1,n-2]+[1<<(64*i) for i in range(1,6)]
    cases += [1+int.from_bytes(hashlib.sha384(f'P-384 public scalar {i}'.encode()).digest(),'big')%(n-1)
              for i in range(32)]
    def be(x):return x.to_bytes(48,'big')
    wire=b''.join(map(be,cases))
    out=subprocess.run([args.qemu,str(runner)],input=wire,capture_output=True,check=True,timeout=90).stdout
    if out!=b''.join(be(pow(s,-1,n)) for s in cases):raise ValueError('native inverse mismatch')
    return {'public_scalars':len(cases),'input_sha256':hashlib.sha256(wire).hexdigest(),
            'outputs_sha256':hashlib.sha256(out).hexdigest()}
