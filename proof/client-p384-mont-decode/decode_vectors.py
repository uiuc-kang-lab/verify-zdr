"""Direct word reduction and both wrapper aliases on the original ARM64 image."""
import hashlib
import subprocess
import tempfile
from pathlib import Path
from decode_machine import B,R,require

NAMES=('bn_from_montgomery_word','bn_from_mont_fixed_top','BN_from_montgomery','BN_MONT_CTX_new','BN_MONT_CTX_free','BN_MONT_CTX_set','BN_CTX_new',
       'BN_CTX_free','BN_bin2bn','BN_bn2binpad','BN_free','bn_wexpand','read','write','__libc_start_main')
def corpus(moduli,history):
    records=[];profiles={}
    for name,m in moduli.items():
        vals={0,1,m-1,m,m+1,R-1,R,(m-1)**2,m*R-1,m*R,m*(R+1),R**2-1}
        for i in range(12):vals.update((B**i,B**(i+1)-1))
        for i in range(15):
            v=int.from_bytes(hashlib.shake_256(f'decode-{i}'.encode()).digest(96),'big');vals.add(v)
        for point,md,raw in history:
            obs=[int.from_bytes(v,'big') for v in ((md,raw[:48],raw[48:]) if name=='order' else (point[1:49],point[49:]))]
            for u in obs:vals.add(u%m*R%m);vals.add((u%m)**2)
        counts={'cases':0,'bounded':0,'uncanonical':0,'retained_high':0}
        for x in sorted(vals):
            used=(x.bit_length()+63)//64
            for top in sorted({used,12} | (set(range(13)) if x==0 else set())):
                q=(-x*pow(m,-1,R))%R;c=(x+q*m)//R
                require(x+q*m==c*R,'invalid oracle');z=c if c<m else c-m
                require(0<=z<R and z%m==x*pow(R,-1,m)%m,'unscaled result')
                require(x>=m*R or z<m,'canonical-domain result')
                counts['cases']+=1;counts['bounded']+=int(x<m*R);counts['uncanonical']+=int(z>=m);counts['retained_high']+=int(c>=R)
                data=top.to_bytes(8,'little')+m.to_bytes(48,'big')+x.to_bytes(96,'big')
                out=b''.join(z.to_bytes(48,'big')+bytes((6 if i<3 else (z.bit_length()+63)//64,0)) for i in range(5))+bytes([0])
                records.append((data,out))
        require(all(counts.values()),'missing fixture category');profiles[name]=counts
    return records,profiles

def run(args,entries,moduli,history,builder,client,here):
    selected={('libc_start' if n=='__libc_start_main' else n):entries[n] for n in NAMES}
    rows,stats=corpus(moduli,history);work=b''.join(x for x,_ in rows);expected=b''.join(y for _,y in rows)
    with tempfile.TemporaryDirectory(dir=args.tmpdir) as tmp:
        root=Path(tmp);asm=root/'public.s'
        subprocess.run([args.clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
                        '-fno-asynchronous-unwind-tables','-S',here/'public.c','-o',asm],check=True)
        startup=(here.parent/'client-p384/fixture.S').read_text().split('run_case:\n');require(len(startup)==2,'startup')
        exe=builder(args.elf,root,args.clang,args.lld,selected,startup[0]+asm.read_text(),client)
        result=subprocess.run([args.qemu,exe],input=work,capture_output=True,check=True,timeout=90)
    require(result.stdout==expected and not result.stderr,'original ARM64 reductions differ')
    return {'profiles':stats,'routines_per_case':5,'input_sha256':hashlib.sha256(work).hexdigest(),'output_sha256':hashlib.sha256(result.stdout).hexdigest()}
