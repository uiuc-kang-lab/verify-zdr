"""Independent arithmetic oracle and untouched ARM64 public arithmetic fixture."""
import hashlib
import subprocess
import tempfile
from pathlib import Path
from mont_trace import B,R
from layout import require

NAMES=('bn_mul_mont','bn_to_mont_fixed_top','BN_from_montgomery','BN_mod_mul_montgomery','BN_MONT_CTX_new','BN_MONT_CTX_free','BN_MONT_CTX_set','BN_CTX_new',
       'BN_CTX_free','BN_bin2bn','BN_bn2binpad','BN_free','BN_is_negative','read','write','__libc_start_main')
def raw_oracle(m,a,b):
    n0=(-pow(m,-1,B))%B;t=0
    for j in range(6):
        v=t+a*((b>>(64*j))%B);q=(v*n0)%B
        require((v+m*q)%B==0,'cancellation');t=(v+m*q)//B
        require(0<=t<2*m,'unreduced bound')
    z=t-m if t>=m else t
    require(z==a*b*pow(R,-1,m)%m,'independent residue')
    return z,t

def corpus(moduli,history):
    records=[];stats={}
    for label,m in moduli.items():
        vals=[0,1,2,m-1,m-2,R%m,R**2%m,2**319,2**320,2**383]
        pairs={(v,v) for v in vals}|{(v,m-1) for v in vals}
        for i in range(30):
            choose=lambda s:int.from_bytes(hashlib.sha384(f'{label}-{s}-{i}'.encode()).digest(),'big')%m
            pairs.add((choose('a'),choose('b')))
        if label=='order':
            for _,md,raw in history:
                d=int.from_bytes(md,'big');r=int.from_bytes(raw[:48],'big');s=int.from_bytes(raw[48:],'big')
                pairs.update([(d%m,s),(r,s),(s,R**2%m)])
        else:
            for point,_,_ in history:
                require(len(point)==97 and point[0]==4,'P-384 point encoding')
                x=int.from_bytes(point[1:49],'big');y=int.from_bytes(point[49:],'big')
                pairs.update([(x,y),(x,x),(y,y)])
        counts={'native_runs':0,'subtracted':0,'kept':0,'seventh_word_set':0,'normalized_six_word_factors':0}
        for a,b in sorted(pairs):
            for mode in range(5 if a==b else 3):
                z,t=raw_oracle(m,a,b);counts['native_runs']+=1
                counts['subtracted' if t>=m else 'kept']+=1
                counts['seventh_word_set']+=int(t>=R)
                counts['normalized_six_word_factors']+=int(min(a,b)>=B**5)
                data=b''.join(v.to_bytes(width,'little') for v,width in [(mode,8),((-pow(m,-1,B))%B,8),(m,48),(a,48),(b,48)])
                records.append((data,z.to_bytes(48,'big')*2+((a*R)%m).to_bytes(48,'big')+a.to_bytes(48,'big')))
        require(all(counts.values()),'incomplete public fixture classes');stats[label]=counts
    return records,stats

def run(args,entries,moduli,history,builder,client,here):
    selected={('libc_start' if n=='__libc_start_main' else n):entries[n] for n in NAMES}
    records,stats=corpus(moduli,history);work=b''.join(v for v,_ in records);want=b''.join(v for _,v in records)
    with tempfile.TemporaryDirectory(dir=args.tmpdir) as tmp:
        t=Path(tmp);asm=t/'public.s'
        subprocess.run([args.clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
                        '-fno-asynchronous-unwind-tables','-S',here/'public.c','-o',asm],check=True)
        startup=(here.parent/'client-p384/fixture.S').read_text().split('run_case:\n')
        require(len(startup)==2,'unexpected startup')
        exe=builder(args.elf,t,args.clang,args.lld,selected,startup[0]+asm.read_text(),client)
        out=subprocess.run([args.qemu,exe],input=work,capture_output=True,timeout=90,check=True)
    require(out.stdout==want and not out.stderr,'native Montgomery products disagree')
    return {'profiles':stats,'historical_public_order_signatures':len(history),'input_sha256':hashlib.sha256(work).hexdigest(),
            'output_sha256':hashlib.sha256(out.stdout).hexdigest()}
