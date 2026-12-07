"""Run the original selected group method on independently generated public points."""
import hashlib
from pathlib import Path
import subprocess
import tempfile
from dispatch import CLIENT,P
from mulvectors import public
from check_primitive_vectors import build_linked_runner

HERE=Path(__file__).resolve().parent
NAMES=('__libc_start_main','read','write','BN_new','BN_bin2bn','BN_CTX_new','BN_bn2binpad',
       'EC_GROUP_new_by_curve_name','EC_KEY_new','EC_KEY_set_group','EC_KEY_get0_group','EC_POINT_new',
       'EC_POINT_set_Jprojective_coordinates_GFp','EC_POINT_set_to_infinity','EC_POINT_is_on_curve',
       'ossl_ec_GFp_mont_field_decode','ossl_ec_GFp_simple_points_make_affine')

def run(elf,sym,clang,lld,qemu):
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
        cases={'empty':(0,0),'unit':(1,0),'infinity':(1,1),'pair':(2,0),'infinite_first':(2,1),
               'infinite_last':(2,2),'all_infinite':(16,65535),'all_finite':(16,0),'mixed':(16,0x524a)}
        for cpu in ('max','cortex-a53'):
            rows[cpu]={}
            for name,(n,mask) in cases.items():
                packet=bytes([n]);expected=b''
                for i in range(n):
                    x,y=public((2*i+1)*(-1 if i%2 else 1))
                    z=(1,17,2,P-1,3,194)[i%6]
                    coordinates=(x*z*z%P,y*z**3%P,z)
                    inf=(mask>>i)&1
                    enc=lambda parts:b''.join(n.to_bytes(48,'big') for n in parts)
                    packet+=bytes([inf])+enc(coordinates)
                    expected+=bytes([1-inf])+enc((coordinates[0],coordinates[1],0) if inf else (x,y,1))
                r=subprocess.run([qemu,'-cpu',cpu,runner],input=packet,capture_output=True,timeout=45,check=True)
                if r.stdout!=expected:raise ValueError(f'wrong linked public normalization in {name}')
                rows[cpu][name]={'points':n,'infinity_mask':mask,'sha256':hashlib.sha256(r.stdout).hexdigest()}
    return rows
