"""Check invariant values from ordinary, unmodified linked curve operations."""
import hashlib
from pathlib import Path
import subprocess
import tempfile
from dispatch import GX,GY,P

SYMS=('EC_GROUP_new_by_curve_name','EC_GROUP_free','EC_GROUP_get0_generator','BN_CTX_new','BN_CTX_free',
      'EC_POINT_new','EC_POINT_free','EC_POINT_copy','EC_POINT_dbl','EC_POINT_invert',
      'EC_POINT_set_to_infinity','ossl_ec_point_blind_coordinates','BN_bn2binpad','write')

def replay(args,root,entries,builder,client):
    here=Path(__file__).resolve().parent
    links={n:entries[n] for n in SYMS};links['libc_start']=entries['__libc_start_main']
    with tempfile.TemporaryDirectory(dir=args.tmpdir,prefix='blind-') as tmp:
        work=Path(tmp);asm=work/'public.s'
        subprocess.run([args.clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
                        '-fno-asynchronous-unwind-tables','-fno-vectorize','-fno-slp-vectorize',
                        '-fno-jump-tables','-S',here/'public.c','-o',asm],check=True)
        pre,_=(root/'proof/client-p384/fixture.S').read_text().split('run_case:\n')
        app=builder(args.elf,work,args.clang,args.lld,links,pre+asm.read_text(),client)
        packet=subprocess.check_output([args.qemu,str(app)],timeout=90)
    if len(packet)!=5*290:raise ValueError('missing snapshot')
    rinv=pow(2**384,-1,P)
    def unpack(b):
        a=[int.from_bytes(b[i:i+48],'big') for i in (0,48,96)]
        if any(v>=P for v in a) or b[144] not in (0,1):raise ValueError('bad coordinate shape')
        return [v*rinv%P for v in a],b[144]
    def affine(t):
        x,y,z=t
        return (x*pow(z,-2,P)%P,y*pow(z,-3,P)%P) if z else None
    slope=(3*GX*GX-3)*pow(2*GY,-1,P)%P
    dx=(slope*slope-2*GX)%P;dy=(slope*(GX-dx)-GY)%P
    names=['G','G previously blinded','2G','-G','infinity']
    expected=[(GX,GY),(GX,GY),(dx,dy),(GX,P-GY),None]
    public=bytearray();last=None
    for i,(name,want) in enumerate(zip(names,expected)):
        s=packet[290*i:290*(i+1)];old,flag=unpack(s[:145]);new,flag1=unpack(s[145:])
        if i==1 and old!=last:raise ValueError('not the same point across repeated blinding')
        if flag and old[2]!=1 or flag1 or affine(old)!=want or affine(new)!=want:
            raise ValueError('incorrect public point or Z flag on '+name)
        if want:
            factor=new[2]*pow(old[2],-1,P)%P
            if not(0<factor<P and [(a*pow(factor,n,P))%P for a,n in zip(old,(2,3,1))]==new):
                raise ValueError('incorrect Jacobian rescaling')
            # Each finite vector's nontrivial result witnesses a real completed
            # blinding operation. lambda=1 is mathematically valid but would
            # not distinguish the fallback in that particular replay.
            if factor==1:raise ValueError('inconclusive finite fixture (unit factor); retry')
            public+=b'\x04'+b''.join(v.to_bytes(48,'big') for v in want)
        else:public+=b'\x00'
        last=new
    return {'cases':names,'ordinary_field_nonunit_samples':4,'public_point_encoding_sha256':hashlib.sha256(public).hexdigest()}
