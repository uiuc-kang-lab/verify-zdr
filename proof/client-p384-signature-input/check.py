#!/usr/bin/env python3
"""Check the ordinary pinned client's scalar and digest imports, including allocation failures."""
import argparse
import hashlib
import itertools
import json
from pathlib import Path
import struct
import sys
import tempfile

sys.dont_write_bytecode = True
HERE = Path(__file__).resolve().parent
LEAF = Path("proof/client-p384-signature-input")
ROOT = HERE.parents[1]
CLIENT = "4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
PARENTS = {
    "proof/client-p384-import/evidence.json": "3dae8fc081ab686233e295532df5b682a4a5246256472926ee568cb638c7733c",
    "proof/client-p384-context-pool/evidence.json": "0d6d4586db378f9237b0f2fb1e43115106d32cc91cdd98ee3b13324e6d05fffd",
    "proof/client-p384-order/evidence.json": "155e81afa8796e3cc5410f3ca2d7dd6985ec4d0ba5eb7dce312ca79b80a67882",
    "proof/client-p384/scalar-evidence.json": "5e0fc4f40c387180b7e57ac7c50372a0fcb6af558dc4be9a319ca5df1f6dc998",
    "proof/client-p384-verdict/evidence.json": "7745a0914976ed1114d6b18e00a9ed658024f9889ee3083ce2fa95a25065de9d",
}


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(ok, message):
    if not ok:
        raise ValueError(message)


def dependencies(root):
    sys.path[:0] = [str(root/"proof"/p) for p in
                    ("client-p384-field-add","client-cose-signature","nsm-issuer","client-p384")]


def symbols(image):
    from dispatch import integration
    actual, _ = integration.native.elf.machine.symbols(image)
    names = ("BN_bin2bn", "bin2bn", "bn_expand2", "CRYPTO_calloc", "CRYPTO_zalloc",
             "CRYPTO_free", "malloc", "free", "memset", "ERR_new", "ERR_set_debug", "ERR_set_error",
             "BN_free", "ossl_ecdsa_simple_verify_sig","__libc_start_main","write")
    bound = {}
    for name in names:
        [entry] = [row for row in actual if row["symbol"] == name]
        pc, count = entry["address"], entry["size"]
        data = integration.native.elf._linked_data(image,pc,count,5)
        bound[name] = dict(symbol=name, pc=hex(pc), bytes=count, sha256=sha(data))
    return bound


def caller_cuts(image):
    from dispatch import integration
    for site, target in ((0x38f6a4,0x3910a4),(0x38f6e4,0x3910a4),
                         (0x3910e0,0x3a690c),(0x3cbbf0,0x3a690c),(0x3cbc38,0x3a7f88)):
        data = integration.native.elf._linked_data(image,site,4,5)
        word = int.from_bytes(data, "little")
        expected = 0x94000000 | (((target-site)//4)&0x3ffffff)
        require(word == expected, "original caller BL")
    return dict(signature_calls=["0x38f6a4","0x38f6e4"],shared_rust_entry="0x3910d4",
                rust_success="0x3910e8",rust_error="0x3910f4",digest_entry="0x3cbbe4",
                digest_success_first_product="0x3a7f88",digest_error="0x3cbcf4")


def prove_imports(image):
    from execution import import_value
    rows = {}
    for borrowed in (False,True):
        for failed in (None,"limbs"):
            name = ("borrowed" if borrowed else "owned") + ("_success" if failed is None else "_limb_failure")
            rows[name] = [[n, *import_value(image,n,borrowed,failed)] for n in range(49 if failed is None else 48)]
    # Failure precedes the first input-byte load. In this case all 48 bytes
    # are independent, including the first byte, without a leading-zero premise.
    rows["owned_descriptor_failure"] = [[None,*import_value(image,0,False,"descriptor")]]
    return rows


def budget(groups):
    owned = [row[3] for row in groups["owned_success"]]
    borrowed = [row[3] for row in groups["borrowed_success"]]
    maxima = [0,0]
    for r, s, digest in itertools.product(owned,owned,borrowed):
        sequence = r+s+digest
        maxima = [max(maxima[0],len(sequence)), max(maxima[1],sum(sequence))]
    require(maxima == [5,192], "combined input allocation maximum")
    for role in ("owned","borrowed"):
        success = groups[role+"_success"]
        for k,_,_,requests,_ in groups[role+"_limb_failure"]:
            require(requests == success[k][3], "failed allocation includes the final request")
    descriptor = groups["owned_descriptor_failure"][0][3]
    require(all(descriptor == row[:1] for row in owned), "descriptor failure is first request")
    return dict(maximum_malloc_calls=maxima[0], maximum_requested_payload_bytes=maxima[1],
                successful_width_combinations=len(owned)**2*len(borrowed),
                qualifying_operations=["signature r import","signature s import","digest import into empty ordinary scratch"])


def semantic_controls(image):
    from execution import allocator, import_value, Slice
    segments = Slice(image,0x3a690c).segments
    checks = (
        ("descriptor_size",0x3a698c,0x52800300,0x52800400,lambda d:import_value(d,0,False,None),"x0 at"),
        ("descriptor_release",0x3a6c94,0xaa1503e0,0xaa1f03e0,lambda d:import_value(d,0,False,"limbs"),"x0 at"),
        ("wrong_product_input",0x3cbc28,0xaa1803e1,0xaa1a03e1,lambda d:import_value(d,2,True,None),"x1 at"),
        ("short_zeroing",0x56c4dc,0x3c9f0080,0xd503201f,lambda d:allocator(d,24,True,False,False),"allocator omitted"),
        ("lost_byte_high_bit",0x3a6aa4,0x92401d6b,0x9240196b,lambda d:import_value(d,0,False,None),"unproved slice instruction address"),
    )
    results = {}
    for label,pc,original,altered,run,prefix in checks:
        modified = bytearray(image)
        [off] = [o+pc-a for a,_,o,n,f in segments if f == 5 and a <= pc < a+n]
        require(struct.unpack_from("<I",image,off)[0] == original,"control input opcode")
        struct.pack_into("<I",modified,off,altered)
        try:
            run(bytes(modified))
        except ValueError as err:
            require(str(err).startswith(prefix), "wrong control outcome: "+str(err)[:170])
        else:
            raise ValueError("accepted semantic control "+label)
        results[label] = dict(pc=hex(pc), rejected_claim=prefix, kind="SMT counterexample" if prefix.startswith("unproved") else "witness")
    return results


def verify(args, work):
    import triton
    import capstone
    root = args.source.resolve()
    dependencies(root)
    from execution import allocator
    from import_replay import native
    data = args.elf.read_bytes()
    require(sha(data) == CLIENT,"wrong pinned ARM64 client")
    for path,wanted in PARENTS.items():
        require(sha((root/path).read_bytes()) == wanted,"parent "+path)
    parent = json.loads((root/"proof/client-p384-context-pool/evidence.json").read_bytes())
    pinned = parent["tool_sha256"]
    for name in ("clang","lld","qemu"):
        require(sha(getattr(args,name).read_bytes()) == pinned[name],name)
    require(sha(Path(triton.__file__).read_bytes()) == pinned["triton"],"Triton")
    for lib in Path(triton.__file__).with_name("triton_library.libs").iterdir():
        if lib.is_file():
            require(sha(lib.read_bytes()) == pinned[lib.name],lib.name)
    cap = sha(Path(capstone._cs._name).read_bytes())
    growth_path = "proof/client-p384-blind-growth/evidence.json"
    growth = (root/growth_path).read_bytes()
    require(sha(growth) == parent["parents_sha256"][growth_path], "parent decoder identity")
    checked_cap = json.loads(growth)["decoder_library_sha256"]
    require(cap == checked_cap,"Capstone")
    bind = symbols(data)
    groups = prove_imports(data)
    allocations = []
    for array, widths in ((False,[24]),(True,range(8,49,8))):
        for size, started, fail in itertools.product(widths,(False,True),(False,True)):
            allocations.append([array,size,started,fail,*allocator(data,size,started,fail,array)])
    controls = semantic_controls(data)
    vectors = native(args,root,HERE,work,bind)
    inputs = {str(LEAF/name):sha((HERE/name).read_bytes()) for name in
              ("README.md","check.py","execution.py","public.c","import_replay.py")}
    for name in ("proof/client-p384/fixture.S","proof/client-p384/vectors.py",
                 "proof/client-p384-blind-growth/evidence.json","experiments/arm64-client/profiles.json",
                 "tee/nitro/aws-root.der","tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin"):
        inputs[name] = sha((root/name).read_bytes())
    for module in tuple(sys.modules.values()):
        file = getattr(module,"__file__",None)
        if file and file.endswith(".py"):
            path = Path(file).resolve()
            if path.is_relative_to(root):
                inputs[path.relative_to(root).as_posix()] = sha(path.read_bytes())
    return dict(schema=1, scope="Ordinary selected client: scalar and digest import allocation, value and error cuts",
                client_sha256=CLIENT, inputs_sha256=inputs, parents_sha256=PARENTS,
                linked_symbols=bind, solvers=["Z3","Bitwuzla"], tool_sha256=dict(pinned,capstone=cap),
                import_cases=groups, import_columns=["leading_zero_bytes","steps","symbolic_claims","malloc_bytes","freed"],
                allocation=dict(budget(groups), entry_columns=["array","bytes","customization_bit_set","failed","steps","symbolic_claims"],
                                entries=allocations,default_malloc_slot="0x607db8",default_free_slot="0x607dc8"),
                caller_cuts=caller_cuts(data),
                semantic_controls=controls,native_fixture=vectors)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("elf",type=Path)
    parser.add_argument("--source",type=Path,default=ROOT)
    for name in ("clang","lld","qemu"):
        parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--tmpdir",type=Path)
    parser.add_argument("--check",type=Path)
    parser.add_argument("--output",type=Path)
    args = parser.parse_args()
    args.elf = args.elf.resolve()
    for name in ("clang","lld","qemu"):
        setattr(args,name,getattr(args,name).absolute())
    with tempfile.TemporaryDirectory(dir=args.tmpdir) as work:
        doc = json.dumps(verify(args,Path(work)),indent=2,sort_keys=True)+"\n"
    if args.check:
        require(args.check.read_text() == doc,"receipt changed")
    if args.output:
        args.output.write_text(doc)
    elif not args.check:
        print(doc,end="")


if __name__ == "__main__":
    main()
