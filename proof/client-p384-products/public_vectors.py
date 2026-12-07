"""Ordinary positive products in the pinned image and both callback output layouts."""
from pathlib import Path
import hashlib
import subprocess
import tempfile


def corpus(order,history):
    B=1<<64;mask=(1<<384)-1
    pairs={(0,1),(0,order-1),(1,1),(1,order-1),(mask,order-1),(order,order-1),(order-1,order-1),
           (B+1,B+3),(mask,1),(mask,mask),(2,1<<383)}
    for i in range(1,7):
        for j in range(1,7):
            pairs.add((B**i-1,B**j-1))
            pairs.add((B**(i-1),B**(j-1)))
    historical=[]
    for _,digest,raw in history:
        d=int.from_bytes(digest,'big');r=int.from_bytes(raw[:48],'big');s=int.from_bytes(raw[48:],'big')
        w=pow(s,-1,order)
        pairs.update(((d,w),(r,w)))
        historical.append({'u1':f'{d*w%order:096x}','u2':f'{r*w%order:096x}',
                           'product_bits':[(d*w).bit_length(),(r*w).bit_length()]})
    return sorted(pairs),historical

def run(elf,entries,order,history,clang,lld,qemu,tmpdir,build_linked_runner,client,here):
    names=('BN_mul','BN_mod_mul','EC_GROUP_new_by_curve_name','EC_GROUP_get0_order','EC_GROUP_free',
           'BN_CTX_new','BN_CTX_free','BN_bin2bn','BN_bn2binpad','BN_is_negative','BN_free','read','write','__libc_start_main')
    selected={('libc_start' if n=='__libc_start_main' else n):entries[n] for n in names}
    with tempfile.TemporaryDirectory(dir=tmpdir) as tmp:
        t=Path(tmp);asm=t/'public.s'
        subprocess.run([clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
                        '-fno-asynchronous-unwind-tables','-S',here/'public.c','-o',asm],check=True)
        startup=(here.parent/'client-p384/fixture.S').read_text().split('run_case:\n')
        if len(startup)!=2:raise ValueError('missing shared fixture startup')
        exe=build_linked_runner(elf,t,clang,lld,selected,startup[0]+asm.read_text(),client)
        pairs,examples=corpus(order,history)
        work=b''.join(a.to_bytes(48,'big')+w.to_bytes(48,'big') for a,w in pairs)
        output=subprocess.run([qemu,exe],input=work,capture_output=True,timeout=60,check=True)
    wanted=b''.join((a*w).to_bytes(96,'big')+((a*w)%order).to_bytes(48,'big')*2 for a,w in pairs)
    if output.stdout!=wanted or output.stderr:raise ValueError('selected full product or modular outputs differ')
    floor=lambda n:(n & ((1<<384)-1))%order
    witnesses=sum(floor(a*w)!=a*w%order for a,w in pairs)
    if not witnesses or len(examples)!=6:raise ValueError('missing wide product or original signature coverage')
    return {'public_operand_pairs':len(pairs),'full_width_768_bit_cases':sum((a*w).bit_length()==768 for a,w in pairs),
            'wrong_384_bit_truncation_distinguished':witnesses,'public_history_cases':examples,
            'input_sha256':hashlib.sha256(work).hexdigest(),'output_sha256':hashlib.sha256(output.stdout).hexdigest()}
