"""Known public two-scalar point products on the original instructions."""
NAMES=('__libc_start_main','read','write','EC_GROUP_new_by_curve_name','EC_KEY_new','EC_KEY_set_group',
       'EC_KEY_set_public_key','EC_KEY_get0_group','EC_KEY_get0_public_key','EC_POINT_new','BN_CTX_new','BN_new',
       'BN_bin2bn','BN_bn2binpad','EC_POINT_set_affine_coordinates','EC_POINT_is_on_curve','EC_POINT_mul',
       'EC_POINT_is_at_infinity','EC_POINT_get_affine_coordinates')

from pathlib import Path
import hashlib
import subprocess
import tempfile
from dispatch import CLIENT,GX,GY,N
from cryptography.hazmat.primitives.asymmetric import ec
from check_primitive_vectors import build_linked_runner

HERE=Path(__file__).resolve().parent


def public(k):
    if k%N==0:return None
    # Public, predetermined multiples of the SEC 2 generator.
    p=ec.derive_private_key(k%N,ec.SECP384R1()).public_key().public_numbers()
    return p.x,p.y


def run(elf,sym,clang,lld,qemu):
    if public(1)!=(GX,GY):raise ValueError('host public generator differs from linked SEC 2 data')
    cases=[('both_zero',7,0,0),('generator_only',19,13,0),('public_only',7,0,13),
           ('both_one',11,1,1),('cancellation',17,N-17,1),('cancellation_to_one',17,N-16,1),
           ('both_upper',23,N-1,N-1)]
    for lo,hi in ((19,20),(69,70),(299,300)):
        cases.append((f'width_{lo}_{hi}',37,(1<<lo)-1,(1<<hi)-1))
        cases.append((f'width_{hi}_{lo}',37,(1<<hi)-1,(1<<lo)-1))
    for i in range(4):
        f=lambda n:int.from_bytes(hashlib.sha384(f'public-p384-wnaf-{i}-{n}'.encode()).digest(),'big')%N
        cases.append((f'full_{i}',f(0),f(1),f(2)))
    entries={}
    for n in NAMES:
        pc,b=sym[n]
        entries['libc_start' if n=='__libc_start_main' else n]=dict(symbol=n,pc=hex(pc),bytes=len(b),sha256=hashlib.sha256(b).hexdigest())
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp);asm=work/'probe.s'
        subprocess.run([clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
                        '-fno-asynchronous-unwind-tables','-S',HERE/'public.c','-o',asm],check=True)
        prefix=(HERE.parent/'client-p384/fixture.S').read_text().split('run_case:\n')[0]
        runner=build_linked_runner(elf,work,clang,lld,entries,prefix+asm.read_text(),CLIENT)
        rows={}
        for cpu in ('max','cortex-a53'):
            rows[cpu]={}
            for name,k,u1,u2 in cases:
                encode=lambda n:n.to_bytes(48,'big')
                packet=b''.join(encode(n) for n in (*public(k),u1,u2))
                coords=public(u1+k*u2)
                want=bytes([int(coords is not None)])+b''.join(encode(x) for x in (coords or (0,0)))
                res=subprocess.run([qemu,'-cpu',cpu,runner],input=packet,capture_output=True,timeout=30,check=True)
                if res.stdout!=want:raise ValueError('incorrect native P-384 point '+name)
                rows[cpu][name]=dict(public_input_sha256=hashlib.sha256(packet).hexdigest(),
                                     output_sha256=hashlib.sha256(want).hexdigest(),infinity=coords is None)
    return rows
