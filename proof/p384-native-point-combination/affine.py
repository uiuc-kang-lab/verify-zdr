"""Recheck the exact next caller, field/order cuts, and unmodified verification fixtures."""
import hashlib
import json
from pathlib import Path
import sys
from types import SimpleNamespace
from unittest.mock import patch


def check(root, elf, clang, lld, qemu, work):
    # Separate process because earlier articles have different machine.py and
    # kernel.py modules. Import each from its original pinned location.
    leaf=root/'proof/p384-affine-verdict-bridge'
    sys.path.insert(0,str(leaf))
    from contracts import load_receipts,join
    import vectors_bridge
    sys.path.insert(0,str(root/'proof/client-p384-mont-short'))
    import check_short as short
    sys.path.insert(0,str(root/'proof/client-p384-wide-remainder'))
    import proof
    from dispatch import B,CLIENT,GX,GY
    docs=load_receipts(root,CLIENT)
    names=tuple(dict.fromkeys([*short.SYMS,*proof.FUNCS,*vectors_bridge.GUEST,
                               'ossl_ec_GFp_simple_point_get_affine_coordinates']))
    with patch.object(short.base,'FUNCS',names):
        entries,code=short.base.linked(elf)
    arithmetic=join(docs,short.P,short.N,code,entries)
    args=SimpleNamespace(elf=elf,clang=clang,lld=lld,qemu=qemu,work=work)
    vectors=vectors_bridge.run(args,root,entries,CLIENT,short.P,short.N,B,GX,GY,short.base.build_linked_runner)
    files={}
    for module in tuple(sys.modules.values()):
        path=getattr(module,'__file__',None)
        if path and path.endswith('.py') and Path(path).resolve().is_relative_to(root):
            f=Path(path).resolve()
            files[str(f.relative_to(root))]=hashlib.sha256(f.read_bytes()).hexdigest()
    return dict(bridge=arithmetic,original_fixtures=vectors,inputs=files)


if __name__=='__main__':
    print(json.dumps(check(*(Path(s).resolve() for s in sys.argv[1:])),sort_keys=True))
