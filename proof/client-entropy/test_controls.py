#!/usr/bin/env python3
"""Distinguish changed behavior from strict ELF binding failures."""
import argparse
import json
from pathlib import Path
import struct
import tempfile

from check_rng import CLIENT, HERE, ROOT, bindings, integration, loop_vcs, solver_check
from consumer import verify as consumers


def change(image, pc, value):
    base, original = image
    changed = bytearray(original)
    struct.pack_into("<I", changed, pc-base, value)
    return base, bytes(changed)


def reject(name, reason, callback):
    try:
        callback()
    except ValueError as err:
        if reason not in str(err):
            raise
    else:
        raise ValueError(f"accepted mutation {name}")
    print(f"rejected {name}")


def check(elf, solver):
    layout=json.loads((HERE/"layout.json").read_text())
    with tempfile.TemporaryDirectory() as folder:
        root=Path(folder)
        data=integration.bind_code(elf,root,CLIENT,layout)
        img={k:(int(info["pc"],16),(root/(k+".bin")).read_bytes()) for k,info in layout.items()}
        for name, key, pc, mutant in [
            ("use-the-remaining-length-as-pointer-step","osrng",0x513f5c,0x8b130294),
            ("accept-a-short-fill-as-complete","osrng",0x513f60,0xb4fffef3),
            ("retry-EIO-on-direct","osrng",0x513f74,0x3100141f),
            ("retry-EIO-on-fallback","file_fill",0x517778,0x3100141f),
            ("reject-an-exact-fill-in-the-file-loop","file_fill",0x517750,0x540002a0),
        ]:
            result=loop_vcs(change(img[key],pc,mutant),key=="file_fill")
            reject(name,"counterexample: sat",lambda: solver_check(solver,result))

        for name,key,pc,value in [
            ("copy-the-low-challenge-half-twice","challenge",0x51345c,0xad0082a0),
            ("overlap-the-two-ephemeral-halves","secret",0x513bc4,0x3c801261),
            ("miss-the-last-ephemeral-stack-byte","secret",0x513ba0,0x39007bff),
        ]:
            altered=dict(img)
            altered[key]=change(img[key],pc,value)
            reject(name, "differs from" if key=="challenge" or pc==0x513bc4 else "scratch byte",
                   lambda: consumers(altered["challenge"],altered["secret"]))

        # Rebind the actual callback slot in the manifest-independent ELF view.
        part=integration.native.elf._linked_data(data,0x5f0c80,40,6,relro=True)
        pos=data.find(part)
        if pos<0 or data.find(part,pos+1)>=0:
            raise ValueError("OsRng vtable no longer uniquely identifiable")
        bad=bytearray(data)
        struct.pack_into("<Q",bad,pos+24,img["libc_read"][0])
        reject("wrong-resolver-callback","immutable dispatch table",lambda: bindings(bytes(bad),img))
        changed=root/"wrong.elf"
        changed.write_bytes(bad)
        reject("wrong-whole-ELF","ELF SHA-256",lambda: integration.bind_code(changed,root,CLIENT,layout))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf",type=Path)
    parser.add_argument("--solver",type=Path,default=ROOT/".tools/verus/verus-x86-linux/z3")
    args=parser.parse_args()
    check(args.elf,args.solver)
