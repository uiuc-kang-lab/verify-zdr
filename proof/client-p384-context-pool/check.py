#!/usr/bin/env python3
"""Verify the selected native client's ECDSA scratch acquisitions and pool extension."""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
ROOT=HERE.parents[1]
PARENTS={
    "proof/client-p384/evidence.json":"5e80a11baabbb056bf52e6f70b2847af2efee412ff97b9c0c387655a2b86228b",
    "proof/client-p384-import/evidence.json":"3dae8fc081ab686233e295532df5b682a4a5246256472926ee568cb638c7733c",
    "proof/client-p384-blind-growth/evidence.json":"aa74ef4c1893559fa6ca093a82ada2b17320fca246a5d528457f097acf694af0",
}
CLIENT="4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
SYMBOLS=("ossl_ecdsa_simple_verify_sig","BN_CTX_new_ex","BN_CTX_start","BN_CTX_get","bn_init",
         "BN_set_flags","BN_zero_ex","CRYPTO_malloc","CRYPTO_zalloc","CRYPTO_calloc","CRYPTO_free",
         "ERR_new","ERR_set_debug","ERR_set_error","BN_CTX_new","BN_CTX_secure_new","BN_CTX_free",
         "BN_CTX_end","__libc_start_main","write")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def require(ok,label):
    if not ok:raise ValueError(label)


def native_vectors(args,root,work,entries):
    spec=importlib.util.spec_from_file_location("p384_public_vectors",root/"proof/client-p384/vectors.py")
    vectors=importlib.util.module_from_spec(spec)
    spec.loader.exec_module(vectors)
    from dispatch import selected
    from check_primitive_vectors import build_linked_runner
    payloads=[b"".join(record) for record in vectors.historical_signatures()]
    assembly=(root/"proof/client-p384/fixture.S").read_text()
    prefix=assembly.split("run_case:\n",1)[0]
    functions=["BN_CTX_new","BN_CTX_secure_new","BN_CTX_start","BN_CTX_get","BN_CTX_end","BN_CTX_free","write"]
    fixture=work/"allocator"
    fixture.mkdir()
    subprocess.run([args.clang,"-target","aarch64-linux","-ffreestanding","-Os","-fno-stack-protector",
                    "-fno-vectorize","-fno-slp-vectorize","-fno-asynchronous-unwind-tables",
                    "-S",HERE/"public.c","-o",fixture/"public.s"],check=True)
    objects={name:entries[name] for name in functions}
    objects["libc_start"]=entries["__libc_start_main"]
    scratch=build_linked_runner(args.elf,fixture,args.clang,args.lld,objects,prefix+(fixture/"public.s").read_text(),CLIENT)
    _,names,images=selected(args.elf)
    name=names["nitro"]
    pc,raw=images["nitro"]
    actual=work/"verify"
    actual.mkdir()
    runner=build_linked_runner(args.elf,actual,args.clang,args.lld,{
        "verify_sig":dict(symbol=name,pc=hex(pc),bytes=len(raw),sha256=sha(raw)),
        "libc_start":entries["__libc_start_main"]},assembly,CLIENT)
    pcs=[0x3cb9b4,0x3cb9c0,0x3cb9cc,0x3cb9d8,0x3cb9e0]
    trace=work/"selected-registers.log"
    result={}
    for cpu in ("cortex-a53","max"):
        public=subprocess.run([args.qemu,"-cpu",cpu,scratch],capture_output=True,check=True,timeout=45)
        require(public.stdout==bytes([18]) and not public.stderr,"native context pool fixture")
        for payload in payloads:
            run=subprocess.run([args.qemu,"-cpu",cpu,"-one-insn-per-tb","-d","cpu,nochain",
                       "-dfilter",",".join(f"{p:#x}+4" for p in pcs),"-D",trace,runner],
                       input=payload,capture_output=True,timeout=60)
            require(run.returncode==1 and not run.stdout and not run.stderr,"native archived signature verdict")
            frames=[]
            for row in re.split(r"^ PC=",trace.read_text(),flags=re.M)[1:]:
                regs={int(k):int(v,16) for k,v in re.findall(r"\bX(\d\d)=([0-9a-f]{16})",row)}
                frames.append((int(row[:16],16),regs))
            require([f[0] for f in frames]==pcs,"all four real ECDSA scratch return sites")
            base=frames[0][1][0]
            require(base!=0 and base%8==0 and [r[0] for _,r in frames[:4]]==[base+24*i for i in range(4)],
                    "four distinct returned native scratch slots")
            end=frames[-1][1]
            require((end[22],end[26],end[24],end[0])==(base,base+24,base+48,base+72),
                    "real verifier retained the same four slots")
        result[cpu]={"public_pool_growth_and_reborrow":18,"archived_signature_calls":len(payloads),
                     "checked_return_sites":[hex(p) for p in pcs]}
    return result,[sha(p) for p in payloads]


def controls(image,segments,pool):
    cases=(
        ("substituted_second_scratch",0x3cb9c0,0xaa0003fa,0xaa1603fa,lambda im:pool.verifier(im),"x26"),
        ("wrong_block_allocation",0x3a3008,0x52803200,0x52803100,lambda im:pool.pair(im,"one",0,False,False),"x0"),
        ("lost_forward_link",0x3a328c,0xf9000135,0xf900013f,lambda im:pool.pair(im,"chain",0,False,False),"old tail points"),
        ("last_secure_flag",0x3a3258,0x52800101,0x52800081,lambda im:pool.pair(im,"one",0,True,False),"initialized descriptor 15"),
        ("missing_failure_latch",0x3a30ec,0x52800028,0x52800008,lambda im:pool.pair(im,"empty",0,False,True),"context field 56"),
        ("retained_constant_time_bit",0x3a32ac,0x121d7908,0xd503201f,lambda im:pool.pair(im,"chain",1,False,False),"unproved returned former last descriptor"),
    )
    rows={}
    for name,pc,expected,replacement,operation,prefix in cases:
        raw=bytearray(image)
        matches=[off+pc-addr for addr,_,off,n,flags in segments if flags==5 and addr<=pc<addr+n]
        require(len(matches)==1,"mutation mapping")
        off=matches[0]
        require(struct.unpack_from("<I",raw,off)[0]==expected,"unexpected mutation source")
        struct.pack_into("<I",raw,off,replacement)
        try:operation(bytes(raw))
        except ValueError as e:
            require(str(e).startswith(prefix),"unintended control result "+str(e)[:140])
        else:raise ValueError("accepted control "+name)
        rows[name]={"pc":hex(pc),"rejected_claim":prefix,"reason":"solver counterexample" if prefix.startswith("unproved") else "concrete witness"}
    return rows


def verify(args,work):
    import capstone
    root=args.source.resolve()
    sys.path[:0]=[str(root/"proof"/name) for name in
                  ("client-p384-field-add","client-cose-signature","nsm-issuer","client-p384")]
    import pool
    import triton
    from dispatch import integration
    img=args.elf.read_bytes()
    require(sha(img)==CLIENT,"wrong selected client ELF")
    for path,expected in PARENTS.items():require(sha((root/path).read_bytes())==expected,"parent "+path)
    earlier=json.loads((root/"proof/client-p384-blind-growth/evidence.json").read_bytes())
    for k in ("clang","lld","qemu"):
        require(sha(getattr(args,k).read_bytes())==earlier["native_tool_sha256"][k],"tool "+k)
    libs=json.loads((root/"proof/client-p384-field-sub/evidence.json").read_bytes())["tools_sha256"]
    require(sha(Path(triton.__file__).read_bytes())==libs["triton"],"Triton")
    for f in Path(triton.__file__).with_name("triton_library.libs").iterdir():
        if f.is_file():require(sha(f.read_bytes())==libs[f.name],"Triton dependency "+f.name)
    require(sha(Path(capstone._cs._name).read_bytes())==earlier["decoder_library_sha256"],"Capstone")
    symbols=integration.native.elf.machine.symbols(img)[0]
    entries={}
    for name in SYMBOLS:
        [item]=[x for x in symbols if x["symbol"]==name]
        pc,n=item["address"],item["size"]
        raw=integration.native.elf._linked_data(img,pc,n,5)
        entries[name]=dict(symbol=name,pc=hex(pc),bytes=n,sha256=sha(raw))
    full={fail or "success":pool.verifier(img,fail) for fail in (None,"context","frame","pool")}
    pairs={}
    for topo in ("empty","one","chain"):
        for spare in range(1 if topo=="empty" else 2):
            for secure in (False,True):
                for fail in (False,True):
                    key="/".join((topo,str(spare),"secure" if secure else "ordinary","failure" if fail else "success"))
                    pairs[key]=pool.pair(img,topo,spare,secure,fail)
    counter=controls(img,pool.Slice(img,pool.GET).segments,pool)
    replay,payloads=native_vectors(args,root,work,entries)
    inputs={str(Path("proof/client-p384-context-pool")/f):sha((HERE/f).read_bytes()) for f in
            ("check.py","pool.py","public.c","README.md")}
    for name in ("proof/client-p384-field-add/native.py","proof/client-cose-signature/machine.py",
                 "proof/nsm-issuer/request_execution.py","proof/nsm-issuer/response_loops.py",
                 "proof/client-p384/dispatch.py","proof/client-p384/equation.py","proof/client-p384/fixture.S",
                 "proof/client-p384/vectors.py","proof/client-p384-field-sub/evidence.json",
                 "experiments/static-sha256/check_primitive_vectors.py","experiments/arm64-client/profiles.json",
                 "tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin","tee/nitro/aws-root.der"):
        inputs[name]=sha((root/name).read_bytes())
    # Include transitive repository code loaded by the ELF binder and execution
    # engine. The leaf itself may live in a different, sparse checkout.
    for module in tuple(sys.modules.values()):
        file=getattr(module,"__file__",None)
        if file and file.endswith(".py"):
            path=Path(file).resolve()
            if path.is_relative_to(root):
                inputs[path.relative_to(root).as_posix()]=sha(path.read_bytes())
    return dict(schema=1,scope="native ECDSA fresh scratch context and bounded pool extension",
                client_sha256=CLIENT,inputs_sha256=inputs,parents_sha256=PARENTS,linked_symbols=entries,
                callback={"entry":"0x3cb998","continue":"0x3cb9e0","scratch_offsets":[0,24,48,72],
                          "allocation_bytes":[72,128,400],"paths":full},pair_classes=pairs,
                maximum_pair_new_pool_blocks=1,bytes_per_pool_block=400,slots_per_block=16,
                semantic_controls=counter,native_fixture=replay,public_signature_fixture_payload_sha256=payloads,
                solvers=["Z3","Bitwuzla"],tool_sha256=dict(earlier["native_tool_sha256"],**libs))


def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("elf",type=Path)
    ap.add_argument("--source",type=Path,default=ROOT)
    for tool in ("clang","lld","qemu"):ap.add_argument("--"+tool,required=True,type=Path)
    ap.add_argument("--tmpdir",type=Path)
    ap.add_argument("--output",type=Path)
    ap.add_argument("--check",type=Path)
    a=ap.parse_args()
    a.elf=a.elf.resolve()
    for tool in ("clang","lld","qemu"):setattr(a,tool,getattr(a,tool).absolute())
    with tempfile.TemporaryDirectory(dir=a.tmpdir) as tmp:
        doc=json.dumps(verify(a,Path(tmp)),indent=2,sort_keys=True)+"\n"
    if a.check:require(a.check.read_text()==doc,"replayed receipt differs")
    if a.output:a.output.write_text(doc)
    elif not a.check:print(doc,end="")


if __name__=="__main__":main()
