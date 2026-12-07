from pathlib import Path
import hashlib
import subprocess
import tempfile

from short_route import MUL,PUBLIC,FIELD,SQUARE,R

ENTRIES=(MUL,PUBLIC,FIELD,SQUARE)
MODES=('disjoint','left','right','square','square-in-place')


def replay(args,root,entries,classes,builder,client):
    here=Path(__file__).resolve().parent
    linked_names=('EC_GROUP_new_by_curve_name','EC_GROUP_free','BN_CTX_new','BN_CTX_free','BN_new','BN_free',
                  'BN_bin2bn','bn_wexpand','BN_bn2binpad',*ENTRIES,'read','write')
    links={name:entries[name] for name in linked_names}
    links['libc_start']=entries['__libc_start_main']
    with tempfile.TemporaryDirectory(dir=args.tmpdir,prefix='p384-short-') as tmp:
        work=Path(tmp);asm=work/'public.s'
        subprocess.run([args.clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
             '-fno-asynchronous-unwind-tables','-fno-vectorize','-fno-slp-vectorize','-fno-jump-tables','-S',here/'public.c','-o',asm],check=True)
        start,_=(root/'proof/client-p384/fixture.S').read_text().split('run_case:\n')
        elf=builder(args.elf,work,args.clang,args.lld,links,start+asm.read_text(),client)
        wire=bytearray();want=bytearray();padded=0
        for serial,(domain,m,wa,wb,mode,entry) in enumerate(classes):
            for shape in ('normalized','padded'):
                def value(w,tag):
                    if not w:return 0
                    if shape=='padded':return [0,1,7][(serial+tag)%3]
                    low=1<<(64*(w-1));hi=min(m,1<<(64*w))
                    digest=hashlib.sha384(f'public short product {serial} {tag}'.encode()).digest()
                    return low+int.from_bytes(digest,'big')%(hi-low)
                a=value(wa,0);b=a if mode.startswith('square') else value(wb,1)
                padded+=int((a.bit_length()+63)//64!=wa or (b.bit_length()+63)//64!=wb)
                wire+=bytes([int(domain=='field'),ENTRIES.index(entry),MODES.index(mode),wa,wb])
                wire+=a.to_bytes(48,'big')+b.to_bytes(48,'big')
                result=a*b*pow(R,-1,m)%m;top=6 if entry==MUL else (result.bit_length()+63)//64
                want+=bytes([top,0])+result.to_bytes(48,'big')
        native=subprocess.run([args.qemu,str(elf)],input=bytes(wire),capture_output=True,check=True,timeout=90)
        if native.stdout!=want:raise ValueError('native value, width, or sign differs')
        return {'calls':len(want)//50,'physically_zero_padded_calls':padded,
                'input_sha256':hashlib.sha256(wire).hexdigest(),'output_sha256':hashlib.sha256(native.stdout).hexdigest()}
