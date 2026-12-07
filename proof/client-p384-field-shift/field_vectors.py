from hashlib import sha256
from pathlib import Path
import subprocess
import tempfile

from shift import P,HERE


def observed(args,entries,client,build):
    residues={0,1,2,P-1,P-2}
    for j in range(384):
        residues.add(1<<j)
    for scale in (2,4,8):
        for i in range(scale):
            for center in ((i*P)//scale,(i*(1<<384))//scale):
                residues.update(v for v in range(center-2,center+3) if 0<=v<P)
    # Cases around 64-bit and field-reduction boundaries, including
    # second/third corrections after a seven-limb intermediate.
    for j in range(1,7):
        residues.update(v for v in range((1<<(64*j))-3,(1<<(64*j))+4) if 0<=v<P)
    request=bytearray();expected=bytearray();stats=set();seven=0
    for x in sorted(residues):
        for k in (1,2,3):
            y=x;remain=k
            while remain:
                chunk=max(1,min(remain,384-y.bit_length()))
                t=y<<chunk;stats.add((remain,chunk,int(t>=P)))
                seven+=int(t>=1<<384);y=t%P;remain-=chunk
            if y!=x*2**k%P:raise ValueError('bad independent decomposition')
            for alias in (0,4):
                for flags in (0,8):
                    request.append(k|alias|flags)
                    request.extend(P.to_bytes(48,'big')+x.to_bytes(48,'big'))
                    expected.extend(bytes([(y.bit_length()+63)//64,0])+y.to_bytes(48,'big'))
    with tempfile.TemporaryDirectory(dir=args.tmpdir) as folder:
        p=Path(folder);asm=p/'public.s'
        subprocess.run([args.clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
                        '-fno-asynchronous-unwind-tables','-S',HERE/'public.c','-o',asm],check=True)
        startup=(HERE.parent/'client-p384/fixture.S').read_text().split('run_case:\n')[0]
        guest=('BN_new','BN_bin2bn','BN_free','BN_bn2binpad','BN_mod_lshift1_quick','BN_mod_lshift_quick',
               'read','write','__libc_start_main')
        table={('libc_start' if n=='__libc_start_main' else n):entries[n] for n in guest}
        exe=build(args.elf,p,args.clang,args.lld,table,startup+asm.read_text(),client)
        outputs={}
        for cpu in ('max','cortex-a53'):
            r=subprocess.run([args.qemu,'-cpu',cpu,exe],input=request,capture_output=True,timeout=60,check=True)
            if r.stdout!=expected or r.stderr:raise ValueError('native value, input preservation, or normalized shape differs')
            outputs[cpu]=sha256(r.stdout).hexdigest()
    return {'distinct_inputs':len(residues),'cases_per_cpu':len(expected)//50,'outputs_sha256':outputs,
            'seven_limb_steps_before_flag_and_alias_variants':seven,'remaining_chunk_correction':sorted(stats)}
