#!/usr/bin/env python3
"""Check the selected AArch64 client's byte-backed P-384 coordinate blinding."""
import argparse
import ctypes
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
LEAF=Path("proof/client-p384-native-blinding")
ROOT=HERE.parents[1]
CLIENT="4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
REVISION="984584d05b04b3012ecb52ed03c71751a395fee9"
LLVM="3523f50f635d2a1ea47518a392451f2854b92823ceaf1345fb806099dd1a3b8a"
PARENTS={
    "proof/p384-native-point-combination/evidence.json":"03532f0f970a57d8874d64e1c9f9df7b3cb19c8f5ac57452e1b3d8bda069ff40",
    "proof/client-p384-point-blind/evidence.json":"3b2b1f8d1536f78efcd6eb7ed195632f9b0eeaeccdbb2f241afa2ee809a7ad02",
    "proof/client-p384-import/evidence.json":"3dae8fc081ab686233e295532df5b682a4a5246256472926ee568cb638c7733c",
    "proof/client-p384-blind-growth/evidence.json":"aa74ef4c1893559fa6ca093a82ada2b17320fca246a5d528457f097acf694af0",
    "proof/client-p384-signature-input/evidence.json":"0e9163ccb4c4c55a6e8771cb1f2ba7b120f67184159596819bfb8207802ef70a",
}


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok,why):
    if not ok: raise ValueError(why)


def strict(verus,work,name,text,control=False):
    file=work/(name+".rs")
    file.write_text(text)
    run=subprocess.run([verus,"--no-cheating","--num-threads","1",file],cwd=work,
                       capture_output=True,text=True,timeout=150)
    match=re.search(r"verification results:: (\d+) verified, (\d+) errors?",run.stdout+run.stderr)
    require(match is not None,"missing Verus result: "+run.stderr[-1000:])
    n,errors=map(int,match.groups())
    if control:
        require(run.returncode!=0 and errors>0 and "postcondition not satisfied" in run.stderr,
                "semantic mutant survived or failed outside proof: "+name)
    else:
        require(run.returncode==errors==0 and n==12,"strict history replay: "+run.stderr[-1000:])
    return n


def mutable_image(raw,segments,pc,old,new):
    [off]=[o+pc-a for a,_,o,n,f in segments if f==5 and a<=pc< a+n]
    require(struct.unpack_from("<I",raw,off)[0]==old,"wrong control instruction")
    b=bytearray(raw)
    struct.pack_into("<I",b,off,new)
    return bytes(b)


def controls(raw,verus,work,history):
    from draw import draw,provider,range_step
    from execution import Slice
    segments=Slice(raw,0x3ac61c).segments
    cases=[
       ("discard_high_octet",0x3ac7d8,0x0a280128,0x2a1f03e8,lambda image:draw(image,"success"),"original provider octet"),
       ("import_negative_status",0x3ac6b8,0x5400056b,0x54000560,lambda image:draw(image,"private failure"),"import after unsuccessful"),
       ("store_count_during_cleanse",0x41f0c0,0xf800841f,0xf8008401,lambda image:draw(image,"success"),"cleared octet"),
       ("lose_DRBG_length",0x445664,0xaa1303e2,0xaa1f03e2,lambda image:provider(image,"ordinary","built-in DRBG"),"x2 at"),
       ("use_public_provider_mode",0x44560c,0x52800021,0x52800001,lambda image:provider(image,"null","registered provider"),"x1 at"),
       ("compare_exhausted_draw",0x3ac9fc,0x54000102,0x54000103,lambda image:range_step(image,"exhausted"),"comparison after failed or exhausted")]
    out={}
    for name,pc,old,new,fn,claim in cases:
        try:fn(mutable_image(raw,segments,pc,old,new))
        except ValueError as err:
            require(str(err).startswith(claim),f"{name}: wrong counterexample: {err}")
        else:raise ValueError("accepted native control: "+name)
        out[name]=dict(pc=hex(pc),failed_claim=claim)
    for name,old,new in (("wrong_exhaustion","if k+1==100","if k+1==101"),
                         ("reallocate_same_width","if w<=s.capacity","if w<s.capacity"),
                         ("discard_origin_index","Outcome::Scale(i,v)","Outcome::Scale(0,v)")):
        require(history.count(old)==1,"history control anchor: "+name)
        strict(verus,work,name,history.replace(old,new),True)
        out[name]=dict(failed_claim="Verus postcondition")
    return out


def qualify(root,raw,args):
    from triton import __file__ as triton_lib
    import capstone
    from execution import Slice
    from dispatch import integration
    leaf={}
    for name,pin in PARENTS.items():
        path=root/name
        require(sha(path)==pin,"parent "+name)
        obj=json.loads(path.read_bytes())
        require(obj["client_sha256"]==CLIENT,"parent client mismatch")
        leaf[Path(name).parent.name]=obj
    group,blind,imp=(leaf[n] for n in ("p384-native-point-combination","client-p384-point-blind","client-p384-import"))
    pins=leaf["client-p384-signature-input"]["tool_sha256"]
    tool_files={k:getattr(args,k) for k in ("verus","clang","lld","qemu","z3")}
    tool_files.update({k:args.verus.parent/k for k in ("rust_verify","vstd.vir")})
    tool_files["triton"]=Path(triton_lib)
    tool_files["capstone"]=Path(capstone._cs._name)
    tool_files.update({f.name:f for f in Path(triton_lib).with_name("triton_library.libs").iterdir() if f.is_file()})
    require(tool_files.keys()==pins.keys(),"missing or additional tool in selected solver bundle")
    for n,p in tool_files.items():require(sha(p)==pins[n],"different "+n)
    ctypes.CDLL("libLLVM.so.19.1")
    [llvm]=set(Path(line.split()[-1]) for line in Path("/proc/self/maps").read_text().splitlines() if "libLLVM.so.19.1" in line)
    require(sha(llvm)==LLVM,"different ARM disassembler")
    seg=Slice(raw,0x3ac61c)
    symbols,_=integration.native.elf.machine.symbols(raw)
    names=("bnrand","bnrand_range","ossl_bn_get_libctx","CRYPTO_malloc","CRYPTO_clear_free","OPENSSL_cleanse",
           "BN_bin2bn","bin2bn","bn_expand2","RAND_priv_bytes_ex","RAND_get_rand_method","RAND_OpenSSL",
           "ossl_lib_ctx_get_data","rand_get0_private","ossl_provider_random_bytes","EVP_RAND_generate",
           "ossl_ec_GFp_simple_blind_coordinates")
    entries={}
    for name in names:
        [r]=[s for s in symbols if s["symbol"]==name]
        pc,n=r["address"],r["size"]
        entries[name]=[hex(pc),n,hashlib.sha256(seg.static(pc,n,5)).hexdigest()]
    require(int(group["field_hex"],16)==int(blind["selected_prime_hex"],16)==2**384-2**128-2**96+2**32-1,"selected field")
    require(group["parents_sha256"]["proof/client-p384-point-blind/evidence.json"]==PARENTS["proof/client-p384-point-blind/evidence.json"]
            and group["scope"]["blinding_field_successes_required"]==6,"linked point-combination interface")
    require(blind["wnaf_blinding_call"]=="0x3c9998" and blind["relro_slots"]["408"]==[names[-1],entries[names[-1]][0]]
            and blind["private_range"]["compared_positions"]==99 and blind["private_range"]["exhaustion_draw"]==100
            and blind["classified_returns"]["rng"]=={"return":1,"field_entries_reached":0,"point_flag":"preserved"}
            and "BLIND_LINKED_P384" in blind["hol"]["closed"],"original blinding interface")
    for name in ("bnrand","bnrand_range",names[-1]):
        require(entries[name]==blind["linked_symbols"][name],"different range or blinder")
    for name in ("BN_bin2bn","bin2bn","bn_expand2"):
        rec=imp["native_functions"][name]
        require(entries[name]==[rec[k] for k in ("address","bytes","sha256")],"different import or expansion")
    require(["0x3a32c8","cleared"] in imp["context_return_sites_and_origins"] and
            seg.static(0x3ac9d0,4,5)==bytes.fromhex("790c8012"),"initial sign or range count")
    budget=leaf["client-p384-blind-growth"]["budget"]
    require((budget["maximum_new_limb_allocations"],budget["maximum_sum_new_limb_bytes"])==(7,424),"post-draw budget")
    return entries,{**pins,"llvm19":LLVM},group,blind


def verify(args,work):
    root=args.source.resolve()
    sys.path[:0]=[str(root/"proof"/n) for n in ("client-p384-signature-input","client-p384-field-add",
                   "client-cose-signature","nsm-issuer","client-p384")]
    from draw import draw,provider,range_step
    from observe_rng import fixtures
    require(sha(args.elf)==CLIENT,"unselected client")
    raw=args.elf.read_bytes()
    entries,tools,group,blind=qualify(root,raw,args)
    run=subprocess.run([sys.executable,"-B",HERE/"importer.py",root,args.elf,args.z3],check=True,capture_output=True,text=True)
    imports=json.loads(run.stdout)
    paths={c:draw(raw,c) for c in ("success","allocation failure","private failure","import failure")}
    providers={}
    for m in ("null","ordinary","legacy"):
        routes=(("legacy bytes","absent callback") if m=="legacy" else
                ("absent context","absent DRBG","built-in DRBG","registered provider"))
        providers[m]={r:provider(raw,m,r) for r in routes}
    ranges={c:range_step(raw,c) for c in ("over range","below prime","failed","exhausted")}
    history=(HERE/"history.rs").read_text()
    require("0x"+group["field_hex"].removeprefix("0x")+"nat" in history,"Verus field modulus")
    strict_count=strict(args.verus,work,"selected",history)
    neg=controls(raw,args.verus,work,history)
    replay=fixtures(args,root,HERE,work,CLIENT)
    inputs=imports["inputs"]
    for module in tuple(sys.modules.values()):
        file=getattr(module,"__file__",None)
        if file and file.endswith(".py"):
            path=Path(file).resolve()
            if path.is_relative_to(root):inputs[path.relative_to(root).as_posix()]=sha(path)
    for name in ("proof/client-p384/fixture.S","proof/client-p384/vectors.py","proof/client-p384-point-blind/public.c",
                 "experiments/arm64-client/profiles.json","tee/nitro/aws-root.der","tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin"):
        inputs[name]=sha(root/name)
    for name in ("check.py","draw.py","importer.py","observe_rng.py","history.rs","README.md"):
        inputs[str(LEAF/name)]=sha(HERE/name)
    return dict(schema=1,source_revision=REVISION,client_sha256=CLIENT,parents_sha256=PARENTS,inputs_sha256=inputs,
                tools_sha256=tools,linked_symbols=entries,private_draw=paths,private_provider=providers,range_step=ranges,
                import_classes=imports["classes"],field_hex=group["field_hex"],strict_verus_obligations=strict_count,
                theorems=["magnitude_bound","same_value_same_encoding","exact_first_return","choose_last","at_most_one_expansion","requested_bytes"],
                capture=dict(range_draw_call="0x3ac9f0",private_call="0x3ac6b0",import_call="0x3ac800",
                             clear_call="0x3ac820",bytes=48,private_mode=2,strength=0),
                wnaf=dict(site=blind["wnaf_blinding_call"],nonzero_scaling="BLIND_LINKED_P384",
                          range_failure=dict(status=1,field_calls=0,same_coordinates_and_flag=True),
                          partial_field_failure_may_return_one=True),
                storage=dict(temporary_bytes_per_attempt=48,maximum_draw_limb_growth_requests=1,
                             maximum_draw_limb_bytes=48,post_draw_limb_allocations=7,post_draw_limb_bytes=424,
                             combined_requested_limb_bytes=472,combined_maximum_limb_requests=8),
                native=replay,semantic_controls=neg,scope=dict(requires_ordinary_clear_free=True,
                    requires_private_provider_output_frame=True,requires_valid_borrowed_storage=True,
                    requires_post_draw_storage_for_scaling=True,proves_DRBG_entropy=False,
                    proves_outer_termination=False,proves_operator_release=False))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source",type=Path,default=ROOT)
    for name in ("elf","z3","verus","clang","lld","qemu","work"):
        p.add_argument("--"+name,type=Path,required=True)
    p.add_argument("--check",action="store_true")
    args=p.parse_args()
    with tempfile.TemporaryDirectory(dir=args.work) as d:
        result=verify(args,Path(d))
    encoded=json.dumps(result,indent=2,sort_keys=True)+"\n"
    if args.check:
        require(encoded==(HERE/"evidence.json").read_text(),"receipt mismatch")
        print("Verified the selected private draw, retry history and coordinate blinding.")
    else:
        print(encoded,end="")

if __name__=="__main__":main()
