#!/usr/bin/env python3
"""Check native order width and callback length handling in the pinned P-384 verifier."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import struct
import subprocess
import sys
import tempfile
import triton

HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
sys.path.insert(0,str(HERE.parent/'client-p384'))
from dispatch import CLIENT, N, PARAMS, REV, selected, static_bindings, integration
from check_rng import bl, words
from scalars import routines
from width import prefix, iteration, ending
from check_primitive_vectors import build_linked_runner


def require(ok, message):
    if not ok:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def known(artifact):
    data,_,images=selected(artifact)
    static_bindings(data,images)
    symbols,_=integration.native.elf.machine.symbols(data)
    for name in ('EC_GROUP_free','EC_GROUP_get_curve_name','BN_MONT_CTX_new','BN_MONT_CTX_copy','CRYPTO_free','CRYPTO_malloc','ossl_ec_GFp_mont_group_copy','BN_is_odd','ec_precompute_mont_data','EC_GROUP_set_seed','EC_GROUP_get_asn1_flag','OBJ_nid2obj','OBJ_length','ASN1_OBJECT_free','BN_free','BN_CTX_new_ex','EC_GROUP_set_curve_name','EC_POINT_copy','EC_GROUP_set_generator','EC_GROUP_copy','EC_GROUP_get_order','BN_copy','memcpy','BN_new','BN_dup',
                 'BN_set_flags','write','BN_set_word','EC_POINT_set_affine_coordinates','bin2bn','bn_expand2','CRYPTO_zalloc'):
        row,=[s for s in symbols if s['symbol']==name]
        images[name]=(row['address'],integration.native.elf._linked_data(data,row['address'],row['size'],5))
    images.update(routines(data))
    parameter=integration.native.elf._linked_data(data,PARAMS,324,4)
    return data,images,parameter


def code_map(images, names):
    return {p+i:buf[i:i+4] for name in names for p,buf in [images[name]] for i in range(0,len(buf),4)}


def cuts(images, parameter):
    # Group constructor computes seed base + seed_len + 5*field_len.
    field,seed,width,cofactor=struct.unpack_from('<4I',parameter)
    record=parameter[16+seed+5*width:]
    require((field,width,cofactor)==(406,48,1) and record==N.to_bytes(48,'big'),'wrong linked curve record')
    curve=images['EC_GROUP_new_by_curve_name_ex']
    words(curve,0x3c0590,'6940de95 9100429a')
    words(curve,0x3c067c,'8b15035b')
    words(curve,0x3c0840,'0b170ae8 2a1703e1 aa1f03e2 8b28c360')
    bl(curve,0x3c0850,images['BN_bin2bn'][0])
    words(curve,0x3c0854,'aa0003f7 b4000ec0 f94003fa b9400e81 aa1a03e0')
    bl(curve,0x3c0868,images['BN_set_word'][0])
    words(curve,0x3c0870,'34000ea0 aa1803e0 aa1c03e1 aa1703e2 aa1a03e3')
    bl(curve,0x3c0884,images['EC_GROUP_set_generator'][0])
    gen=images['EC_GROUP_set_generator']
    words(gen,0x3c68dc,'aa0203f4 aa0103f5 aa0303f7')
    words(gen,0x3c6a30,'f9400a60 aa1403e1')
    bl(gen,0x3c6a38,images['BN_copy'][0])
    group_copy=images['EC_GROUP_copy']
    words(group_copy,0x3c645c,'aa0103f4')
    words(group_copy,0x3c64d4,'aa0003f3')
    words(group_copy,0x3c6600,'f9400288 39400108 37080128')
    words(group_copy,0x3c660c,'f9400a60 f9400a81')
    bl(group_copy,0x3c6614,images['BN_copy'][0])
    dup=images['EC_GROUP_dup']
    words(dup,0x3c6888,'aa1303e1 aa0003f4')
    bl(dup,0x3c6890,group_copy[0])
    key=images['EC_KEY_set_group']
    bl(key,0x3c5884,dup[0])
    words(key,0x3c5888,'f9000e60')
    words(images['EC_GROUP_get0_order'],0x3c6cd0,'f9400800 d65f03c0')
    cb=images['ossl_ecdsa_simple_verify_sig']
    words(cb,0x3cb9e0,'aa1503e0')
    bl(cb,0x3cb9e4,images['EC_GROUP_get0_order'][0])
    words(cb,0x3cb9e8,'b4000b00 aa0003f9')
    words(cb,0x3cbbbc,'aa1903e0')
    bl(cb,0x3cbbc0,images['BN_num_bits'][0])
    return record


def witness(artifact, images, record, tools):
    clang,lld,qemu=tools
    names=('EC_GROUP_new_by_curve_name','EC_KEY_new','EC_KEY_set_group','EC_KEY_get0_group',
           'EC_GROUP_get0_order','EC_GROUP_get_order','BN_new','BN_dup','BN_set_flags','BN_num_bits','write','__libc_start_main')
    entries={}
    for n in names:
        p,b=images[n]
        entries['libc_start' if n=='__libc_start_main' else n]=dict(symbol=n,pc=hex(p),bytes=len(b),sha256=digest(b))
    with tempfile.TemporaryDirectory(prefix='public-order-') as tmp:
        work=Path(tmp)
        asm=work/'fixture.s'
        subprocess.run([clang,'-target','aarch64-linux','-ffreestanding','-Os','-fno-stack-protector',
                        '-fno-asynchronous-unwind-tables','-S',HERE/'public_order.c','-o',asm],check=True)
        startup=(HERE.parent/'client-p384/fixture.S').read_text().split('run_case:\n')[0]
        exe=build_linked_runner(artifact,work,clang,lld,entries,startup+asm.read_text(),CLIENT)
        cases={}
        for cpu in ['max','cortex-a53']:
            out=subprocess.run([qemu,'-cpu',cpu,exe],capture_output=True,timeout=30,check=True).stdout
            require(len(out)==4*68,'incomplete order objects')
            records=[]
            for i in range(4):
                base=68*i
                top,cap,neg,flags,bits=struct.unpack_from('<5I',out,base)
                require(top==6<=cap<=0x7fffffff and neg==0 and bits==384 and
                        out[base+20:base+68]==record[::-1],'incorrect public order in a real OpenSSL object')
                require(bool(flags&4)==(i==3),'missing ordinary or constant-time-width coverage')
                records.append(dict(top=top,capacity=cap,flags=flags,width=bits))
            cases[cpu]=records
        return cases


def run(args):
    from binding import callback, copy_order, import_order, constructor, duplicate
    from width import Counterexample
    data,images,param=known(args.elf)
    parents={'proof/client-p384/evidence.json':'5e80a11baabbb056bf52e6f70b2847af2efee412ff97b9c0c387655a2b86228b',
             'proof/client-p384/scalar-evidence.json':'5e0fc4f40c387180b7e57ac7c50372a0fcb6af558dc4be9a319ca5df1f6dc998'}
    require(all(digest((ROOT/p).read_bytes())==h for p,h in parents.items()),'changed callback predecessor')
    record=cuts(images,param)
    limbs=[int.from_bytes(record[::-1][i:i+8],'little') for i in range(0,48,8)]
    # The ordinary Montgomery method has the order-copying flag branch.
    from dispatch import CURVE_LIST, GROUP_METHOD, KEY_METHOD, relro
    flags=relro(data,GROUP_METHOD,1)[0]
    require(flags&2==0,'default Montgomery group skipped the order copy')
    names=('BN_num_bits','EC_GROUP_get0_order','ossl_ecdsa_simple_verify_sig','BN_bin2bn','bin2bn','BN_copy')
    code=code_map(images,(*names,'EC_GROUP_new_by_curve_name_ex','EC_GROUP_set_generator','EC_GROUP_dup','EC_GROUP_copy','EC_KEY_set_group','EC_GROUP_get_curve_name','EC_KEY_get0_group'))
    origin=constructor(code,images,CURVE_LIST,relro(data,CURVE_LIST,82*32),PARAMS,param)
    dup=duplicate(code,images,KEY_METHOD,relro(data,KEY_METHOD,48),GROUP_METHOD,relro(data,GROUP_METHOD,48),PARAMS+16)
    cbs=callback(code,images)
    order_import=import_order(code,images,PARAMS+len(param)-48,record)
    transfers=[copy_order(code,images,flag,grow) for flag in (False,True) for grow in (False,True)]
    width=dict(ordinary=prefix(code,False,limbs[-1]),flagged_prefix=prefix(code,True,limbs[-1]),
               loop={case:iteration(code,case,limbs[-1]) for case in ('before','top','after')},
               flagged_suffix=ending(code), result_bits=384,valid_capacity_limbs=[6,2**31-1])
    changes=[
        ('omit_last_width_bit',0x3a62b4,0x2a0803e0,lambda c:prefix(c,False,limbs[-1])),
        ('omit_lower_limb_contribution',0x3a6374,0x2a0c03ec,lambda c:iteration(c,'before',limbs[-1])),
        ('copy_from_destination',0x3a6800,0xf9400261,lambda c:copy_order(c,images,False,False)),
        ('change_digest_import_length',0x3cbbe8,0x528005e1,lambda c:callback(c,images)),
    ]
    rejected=[]
    for label,site,replacement,replay in changes:
        altered=dict(code)
        altered[site]=replacement.to_bytes(4,'little')
        try:replay(altered)
        except Counterexample:rejected.append(label)
        else:raise ValueError('missed semantics control '+label)
    sources=[HERE/'check.py',HERE/'width.py',HERE/'binding.py',HERE/'public_order.c',
             HERE.parent/'client-p384/dispatch.py',HERE.parent/'client-p384/scalars.py',
             HERE.parent/'client-p384/fixture.S',HERE.parent/'client-p384/equation.py',
             ROOT/'experiments/static-sha256/check_primitive_vectors.py']
    return dict(schema=1,client_sha256=CLIENT,revision=REV,parents_sha256=parents,
                selected_order_hex=record.hex(),lsw_first=[f'{v:016x}' for v in limbs],group_method_flags=flags,
                constructor=origin,duplicate=dup,import_order=order_import,bn_copy=transfers,bn_num_bits=width,callback=cbs,
                semantic_controls=rejected,linked_public_objects=witness(args.elf,images,record,(args.clang,args.lld,args.qemu)),
                routine_sha256={n:digest(images[n][1]) for n in (*names,'EC_GROUP_set_generator','EC_GROUP_copy',
                    'EC_GROUP_dup','EC_KEY_set_group','EC_GROUP_new_by_curve_name_ex')},
                sources_sha256={str(p.relative_to(ROOT)):digest(p.read_bytes()) for p in sources},
                triton_sha256=digest(Path(triton.__file__).read_bytes()))


if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('elf',type=Path)
    p.add_argument('--clang',default='clang');p.add_argument('--lld',default='ld.lld')
    p.add_argument('--qemu',default='qemu-aarch64')
    print(json.dumps(run(p.parse_args()),indent=2,sort_keys=True))
