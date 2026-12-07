"""Compare real public point doubling in both layouts to independently computed coordinates."""
from pathlib import Path
import hashlib
import subprocess
import tempfile
from dispatch import CLIENT,P
from mulvectors import public
from check_primitive_vectors import build_linked_runner

HERE=Path(__file__).resolve().parent
NAMES=('__libc_start_main','read','write','memset','EC_GROUP_new_by_curve_name','EC_KEY_new','EC_KEY_set_group',
       'EC_KEY_get0_group','EC_POINT_new','BN_new','BN_CTX_new','BN_bn2binpad','BN_bin2bn',
       'EC_POINT_set_Jprojective_coordinates_GFp','EC_POINT_set_to_infinity','EC_POINT_is_at_infinity',
       'EC_POINT_is_on_curve','EC_POINT_dbl','EC_POINT_get_affine_coordinates','ossl_ec_GFp_mont_field_decode')

def run(elf,sym,clang,lld,qemu):
    entries={}
    for n in NAMES:
        pc,b=sym[n]
        entries['libc_start' if n=='__libc_start_main' else n]=dict(symbol=n,pc=hex(pc),bytes=len(b),sha256=hashlib.sha256(b).hexdigest())
    cases=(('G',1,1),('G_scaled',1,2),('7G',7,1),('7G_scaled',7,17),('negative_scaled',-13,P-1),('infinity',0,0))
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp);asm=work/'probe.s'
        subprocess.run([clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
                        '-fno-asynchronous-unwind-tables','-S',HERE/'public.c','-o',asm],check=True)
        prefix=(HERE.parent/'client-p384/fixture.S').read_text().split('run_case:\n')[0]
        runner=build_linked_runner(elf,work,clang,lld,entries,prefix+asm.read_text(),CLIENT)
        rows={}
        for cpu in ('max','cortex-a53'):
            rows[cpu]={}
            for name,k,z in cases:
                x,y=public(k) if k else (0,0)
                x=x*z*z%P;y=y*z**3%P
                slope=3*(x*x-pow(z,4,P));v=4*x*y*y
                xo=(slope*slope-2*v)%P
                yo=(slope*(v-xo)-8*y**4)%P
                zo=2*y*z%P
                enc=lambda n:n.to_bytes(48,'big')
                expected=bytes([int(z==1),int(bool(k))])+b''.join(map(enc,(*(public(2*k) if k else (0,0)),xo,yo,zo)))
                for alias in (False,True):
                    packet=bytes([int(not k),int(alias)])+b''.join(map(enc,(x,y,z)))
                    r=subprocess.run([qemu,'-cpu',cpu,runner],input=packet,capture_output=True,timeout=30,check=True)
                    if r.stdout!=expected:raise ValueError('incorrect point doubling '+name)
                    rows[cpu][name+('_in_place' if alias else '_separate')]=hashlib.sha256(r.stdout).hexdigest()
    return rows
