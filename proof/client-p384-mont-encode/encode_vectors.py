from pathlib import Path
import hashlib
import subprocess
import tempfile


def replay(args,root,entries,order,field,builder,client):
    here=Path(__file__).resolve().parent
    with tempfile.TemporaryDirectory(prefix='mont-encode-',dir=args.tmpdir) as tmp:
        work=Path(tmp)
        asm=work/'fixture.s'
        subprocess.run([args.clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
            '-fno-asynchronous-unwind-tables','-S',str(here/'public.c'),'-o',str(asm)],check=True)
        startup,_=(root/'proof/client-p384/fixture.S').read_text().split('run_case:\n')
        symbols=('EC_GROUP_new_by_curve_name','EC_GROUP_free','BN_MONT_CTX_new','BN_MONT_CTX_free','BN_MONT_CTX_set',
                 'BN_CTX_new','BN_CTX_free','BN_new','BN_free','BN_bin2bn','BN_bn2binpad','BN_mul',
                 'BN_to_montgomery','bn_to_mont_fixed_top','bn_correct_top','write','read')
        linked={k:entries[k] for k in symbols};linked['libc_start']=entries['__libc_start_main']
        elf=builder(args.elf,work,args.clang,args.lld,linked,startup+asm.read_text(),client)
        radix=1<<384
        wire=bytearray(field.to_bytes(48,'big'));expected=bytearray([6,6,5])
        counts={k:0 for k in ('order_selected','field_selected','field_normalized_RR')};public_tops={}
        for which,m in enumerate((order,field,field)):
            rr=radix*radix%m
            # Cover literal zero, sparse and dense values at every normalized top,
            # the modulus endpoint and equality to RR in a distinct descriptor.
            inputs=sorted({0,m-1,rr,*[1<<(64*i) for i in range(6)],
                           *[min(m-1,(1<<(64*i))-1) for i in range(1,7)]})
            for public in (0,1):
                for mode in (0,1,2):
                    for v in ([rr] if mode==2 else inputs):
                        wire+=bytes([which,public,mode])+v.to_bytes(48,'big')
                        z=v*radix%m
                        top=(z.bit_length()+63)//64 if public else 6
                        expected+=(v*rr).to_bytes(96,'big')+bytes([top,0])+z.to_bytes(48,'big')
                        name=('order_selected','field_selected','field_normalized_RR')[which];counts[name]+=1
                        if public:public_tops.setdefault(name,set()).add(top)
        res=subprocess.run([args.qemu,str(elf)],input=bytes(wire),capture_output=True,check=True,timeout=90)
        if res.stdout!=expected:raise ValueError('native full product/top/sign/forward conversion mismatch')
        return {'cases':counts,'observed_rr_physical_tops':[6,6,5],'public_output_tops':{k:sorted(v) for k,v in public_tops.items()},
                'input_sha256':hashlib.sha256(wire).hexdigest(),'output_sha256':hashlib.sha256(res.stdout).hexdigest()}
