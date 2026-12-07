import hashlib
import subprocess
import tempfile
from pathlib import Path

SYMBOLS=('ossl_ec_GFp_mont_field_inv','BN_mod_exp_mont','BN_to_montgomery','BN_CTX_new','BN_CTX_free','EC_GROUP_new_by_curve_name',
         'EC_GROUP_free','BN_bin2bn','BN_dup','BN_new','BN_free','BN_sub_word','BN_set_flags','BN_bn2binpad','ERR_clear_error','read','write','__libc_start_main')
def replay(args,entries,p,history,builder,client,here):
    r=1<<384;inputs={0,1,2,p-1,p-2,r%p}
    for i in range(6):inputs.add(1<<(64*i));inputs.add(min(p-1,(1<<(64*(i+1)))-1))
    for point,_,_ in history:
        x=int.from_bytes(point[1:49],'big');y=int.from_bytes(point[49:],'big');inputs.update((x,y,(x*y*r)%p))
    records=[(flags,alias,a) for a in sorted(inputs) for flags in ([0,1,2,3,4,5,6,7] if a in (0,1,p-1) else [0,2]) for alias in (0,1)]
    work=b''.join(bytes((flag,alias))+a.to_bytes(48,'big') for flag,alias,a in records)
    expected=bytearray()
    for _,_,a in records:
        z=pow(a,-1,p) if a else 0;top=(z.bit_length()+63)//64
        expected.extend(bytes((top,0,int(a!=0),top))+z.to_bytes(48,'big')*2+(z*r*r%p).to_bytes(48,'big'))
    targets={('libc_start' if n=='__libc_start_main' else n):entries[n] for n in SYMBOLS}
    with tempfile.TemporaryDirectory(dir=args.tmpdir) as scratch:
        tmp=Path(scratch);asm=tmp/'fixture.s'
        subprocess.run([args.clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
                        '-fno-asynchronous-unwind-tables','-S',here/'public.c','-o',asm],check=True)
        startup=(here.parent/'client-p384/fixture.S').read_text().split('run_case:\n')
        if len(startup)!=2:raise ValueError('unexpected fixture startup')
        exe=builder(args.elf,tmp,args.clang,args.lld,targets,startup[0]+asm.read_text(),client)
        outputs={}
        for cpu in ('cortex-a53','max'):
            run=subprocess.run([args.qemu,'-cpu',cpu,exe],input=work,capture_output=True,timeout=150,check=True)
            if run.stdout!=expected or run.stderr:raise ValueError('incorrect field inverse or representation')
            outputs[cpu]=hashlib.sha256(run.stdout).hexdigest()
    return {'public_cases_per_cpu':len(records),'different_public_inputs':len(inputs),'archived_signature_records':len(history),
            'zero_rejections_per_cpu':sum(a==0 for _,_,a in records),'native_output_sha256':outputs,'input_sha256':hashlib.sha256(work).hexdigest()}
