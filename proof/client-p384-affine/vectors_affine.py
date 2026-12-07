"""Independent public P-384 points for the actual group, point and getter routines."""
from pathlib import Path
import hashlib
import subprocess
import tempfile

from dispatch import B, CLIENT, GX, GY, P
from check_primitive_vectors import build_linked_runner
from cryptography.hazmat.primitives.asymmetric import ec

HERE=Path(__file__).resolve().parent
NAMES=('__libc_start_main','read','write','EC_GROUP_new_by_curve_name','EC_KEY_new','EC_KEY_set_group',
       'EC_KEY_set_public_key','EC_KEY_get0_group','EC_KEY_get0_public_key','EC_POINT_new','BN_CTX_new',
       'BN_new','BN_bin2bn','BN_set_word','BN_bn2binpad','EC_POINT_is_on_curve','EC_POINT_set_to_infinity',
       'EC_POINT_set_Jprojective_coordinates_GFp','ossl_ec_GFp_mont_field_decode','EC_POINT_get_affine_coordinates')


def vectors(elf,images,clang,lld,qemu):
    entries={}
    for n in NAMES:
        pc,body=images[n]
        entries['libc_start' if n=='__libc_start_main' else n]=dict(symbol=n,pc=hex(pc),bytes=len(body),
                                                                      sha256=hashlib.sha256(body).hexdigest())
    # Double G independently over the SEC 2 prime field, with a library public-point cross-check.
    slope=(3*GX*GX-3)*pow(2*GY,-1,P)%P
    dx=(slope*slope-2*GX)%P
    dy=(slope*(GX-dx)-GY)%P
    ec.EllipticCurvePublicNumbers(dx,dy,ec.SECP384R1()).public_key()
    public=[('generator',(GX,GY),1),('generator_scaled',(GX,GY),2),('double_scaled',(dx,dy),17),
            ('negative_scaled',(GX,(-GY)%P),P-1),('infinity',None,0)]
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp);asm=work/'probe.s'
        subprocess.run([clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
                        '-fno-asynchronous-unwind-tables','-S',HERE/'public.c','-o',asm],check=True)
        prefix=(HERE.parent/'client-p384/fixture.S').read_text().split('run_case:\n')[0]
        runner=build_linked_runner(elf,work,clang,lld,entries,prefix+asm.read_text(),CLIENT)
        out={}
        for cpu in ('max','cortex-a53'):
            out[cpu]={}
            for name,pt,z in public:
                x,y=pt if pt else (42,0)
                if pt and (y*y - x**3 + 3*x-B)%P:
                    raise ValueError('invalid public input point')
                encode=lambda n:n.to_bytes(48,'big')
                packet=bytes([int(not pt)])+encode(x*z*z%P)+encode(y*z**3%P)+encode(z)
                r=subprocess.run([qemu,'-cpu',cpu,runner],input=packet,capture_output=True,check=True,timeout=30)
                if r.stdout!=bytes([int(pt is not None)])+encode(x)+encode(z)+encode(P)*2+(384).to_bytes(4,"little"):
                    raise ValueError(f'incorrect linked affine result or projective input for {name}')
                out[cpu][name]={'return':int(pt is not None),'x_hex':encode(x).hex(),'z_hex':encode(z).hex()}
    return out
