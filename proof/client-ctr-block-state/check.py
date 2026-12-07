#!/usr/bin/env python3
"""Replay the selected private CTR callback and its retained-scalar support law."""
import argparse
import hashlib
import inspect
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
import tempfile

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
LEAF=Path("proof/client-ctr-block-state")
ROOT=HERE.parents[1]
RETAINED="proof/client-p384-retained-draw/evidence.json"
DRAW="proof/client-p384-native-blinding/evidence.json"
PARENTS={RETAINED:"53f41aae60767e032b07550bef8801b4361651349656e94cff70f5eaa669c1af",
         DRAW:"9c7314c064a994fb770dbb5fb6260b7c72f1345b882aaff6e9f76c56d936159d"}
CLIENT="4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def require(ok,msg):
    if not ok:raise ValueError(msg)


def proof(verus,work,texts,control=None):
    for f,src in texts.items():(work/f).write_text(src)
    (work/"main.rs").write_text("mod history;mod law;mod support;mod sampling;fn main(){}\n")
    opts=["--no-cheating"] if control is None else ["--verify-only-module",control[0],"--verify-function","*"+control[1]]
    run=subprocess.run([verus,"--crate-type","lib","--num-threads","1","--triggers-mode","silent",
                        "--rlimit","25",*opts,work/"main.rs"],cwd=work,text=True,capture_output=True,timeout=300)
    log=run.stdout+run.stderr
    match=re.search(r"verification results:: (\d+) verified, (\d+) errors?",log)
    require(match is not None,"missing Verus result: "+log[-1300:])
    count,errors=map(int,match.groups())
    if control:
        require(run.returncode!=0 and errors>0 and ("postcondition not satisfied" in log or "assertion failed" in log)
                and control[0]+".rs:" in log and "resource limit" not in log and "timed out" not in log,
                "different negative diagnostic "+str(control)+": "+log[-1500:])
    else:
        require(run.returncode==errors==0 and count>=50 and "partial verification" not in log,"strict support proof: "+log[-1300:])
    return count


def controls(args,work,texts,raw):
    from execution import Slice
    from blocks import common,generation
    changes={}
    for name,unit,fn,old,new in (
        ("one_extra_over_range_triple","support","constants","over()==b()-2-low()","over()==b()-1-low()"),
        ("admit_repeated_blocks_scalar_one","support","illustrative_support","ensures !supported(1)","ensures supported(1)"),
        ("forget_block_injectivity","support","source_bytes","requires v<b(),perm(f), x.len()","requires v<b(), x.len()"),
        ("compare_a_hundredth_ticket","sampling","recurrence","if k==99 {power(total(),n+1)","if k==100 {power(total(),n+1)")):
        path=unit+".rs";source=texts[path]
        require(source.count(old)==1,"ambiguous control "+name)
        proof(args.verus,work,texts|{path:source.replace(old,new)},(unit,fn))
        changes[name]=unit+"::"+fn
    regions=Slice(raw,0x4f1fa8).segments
    for name,addr,opcode,claim,tryit in (
        ("omit_advance_by_three",0x4f22ac,0xb9006348,"full big-endian counter block",lambda d:generation(d,"ordinary")),
        ("lose_next_counter",0x4f265c,0x3d8002a0,"new V installed",lambda d:generation(d,"ordinary")),
        ("drop_generation_count",0x4ef74c,0x11000508,"provider generation count",lambda d:common(d,True,False))):
        [off]=[o+addr-a for a,_,o,n,f in regions if f==5 and a<=addr<a+n]
        require(struct.unpack_from("<I",raw,off)[0]==opcode,"changed original word "+name)
        image=bytearray(raw);struct.pack_into("<I",image,off,0xd503201f)
        try:tryit(bytes(image))
        except ValueError as e:require(str(e).startswith(claim),f"{name}: {e}")
        else:raise ValueError("native mutation survived: "+name)
        changes[name]=hex(addr)
    return changes


def verify(args,work):
    root=args.source.resolve()
    sys.path[:0]=[str(root/"proof"/p) for p in ("client-p384-signature-input","client-p384-field-add",
               "client-cose-signature","nsm-issuer","client-p384")]
    import capstone,triton
    from blocks import generation,constructor_slot,common,CLASSES
    import fixtures
    from dispatch import selected,integration
    for name,pin in PARENTS.items():require(sha(root/name)==pin,"different parent "+name)
    retained,draw=[json.loads((root/name).read_bytes()) for name in PARENTS]
    require(sha(args.elf)==CLIENT==retained["client_sha256"]==draw["client_sha256"],"different selected client")
    require(retained["source_revision"]==draw["source_revision"] and retained["private_ctr"]["5"]==["0x50","0x4f0d20"]
            and retained["linked"]["ossl_prov_drbg_generate"][0]=="0x4ef4cc" and
            retained["law"]["maximum_compared"]==99 and draw["wnaf"]["range_failure"]["same_coordinates_and_flag"],
            "different original private callback, counter or caller")
    sources={"law.rs":"proof/client-p384-retained-draw/law.rs","history.rs":"proof/client-p384-native-blinding/history.rs"}
    for name,p in sources.items():require(sha(root/p)==retained["inputs_sha256"][p],"changed original native consumer "+p)
    texts={k:(root/p).read_text() for k,p in sources.items()}
    texts.update({k:(HERE/k).read_text() for k in ("support.rs","sampling.rs")})
    bins={k:getattr(args,k) for k in ("verus","clang","lld","qemu","z3")}
    bins.update({k:args.verus.parent/k for k in ("rust_verify","vstd.vir")})
    bins.update(triton=Path(triton.__file__),capstone=Path(capstone._cs._name))
    bins.update({p.name:p for p in Path(triton.__file__).with_name("triton_library.libs").iterdir() if p.is_file()})
    tools={k:sha(p) for k,p in bins.items()}
    require(all(v==retained["tools_sha256"][k] for k,v in tools.items()),"different native or formal tool")
    crc=work/"crate";crc.mkdir()
    count=proof(args.verus,crc,texts)
    data,names,_=selected(args.elf);syms,_=integration.native.elf.machine.symbols(data)
    entries={}
    for n in ["__libc_start_main",names["nitro"],"drbg_ctr_generate_wrapper","ossl_prov_drbg_generate",
              "drbg_ctr_new_wrapper","ossl_rand_drbg_new","drbg_ctr_generate","ctr_update",
              "EVP_CipherInit_ex","EVP_CipherUpdate","EVP_CIPHER_CTX_new","EVP_CIPHER_CTX_free",
              "EVP_aes_256_ecb","EVP_aes_256_ctr","EVP_EncryptInit_ex","memcpy","memset"]:
        [s]=[s for s in syms if s["symbol"]==n];pc,size=s["address"],s["size"]
        entries[n]=dict(symbol=n,pc=hex(pc),bytes=size,sha256=hashlib.sha256(integration.native.elf._linked_data(data,pc,size,5)).hexdigest(),
                        aliases=[r["symbol"] for r in syms if r["address"]==pc and r["symbol"]!=n])
    routes={f"{case}/df{int(df)}":generation(data,case,df) for case in CLASSES for df in (False,True)}
    failure={n:generation(data,"ordinary",True,n) for n in
              ("IV setup","output update","short output","state update","short update","rekey ECB","rekey CTR")}
    outer={f"{int(ok)}/{int(lock)}":common(data,ok,lock) for ok in (False,True) for lock in (False,True)}
    store=constructor_slot(data)
    negative=controls(args,crc,texts,data)
    native=fixtures.verify(args,root,HERE,work,data,entries)
    require(native["max"]==native["cortex-a53"],"same public inputs produced CPU disagreement")
    require([r["input_sha256"] for r in native["max"]["archives"]]==[r["input_sha256"] for r in retained["native"]["max"]],
            "different original private-call archive")
    b=1<<128;total=b*(b-1)*(b-2);o=(1<<96)-(1<<32)-1;accepted=total-o
    p=int(draw["field_hex"],16)
    require(p==(b-1)*b*b+(b-2)*b+(b-(1<<96)+(1<<32)-1) and o<<288<total and o<<289>total,
            "field digits or conditional exponent")
    require(o**99<<28512<total**99 and o**99<<28513>total**99,"conditional exhaustion exponent")
    inputs={}
    for mod in tuple(sys.modules.values()):
        name=getattr(mod,"__file__",None)
        if name and name.endswith(".py"):
            path=Path(name).resolve()
            if path.is_relative_to(root):inputs[str(path.relative_to(root))]=sha(path)
    for pth in (*sources.values(),"proof/client-p384/fixture.S","proof/client-p384/vectors.py",
                "experiments/arm64-client/profiles.json","tee/nitro/aws-root.der",
                "tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin"):
        inputs[pth]=sha(root/pth)
    for n in ("check.py","blocks.py","fixtures.py","public.S","support.rs","sampling.rs","README.md"):
        inputs[str(LEAF/n)]=sha(HERE/n)
    return dict(schema=1,client_sha256=CLIENT,source_revision=draw["source_revision"],parents_sha256=PARENTS,
                inputs_sha256=inputs,tools_sha256=tools,linked=entries,constructor=store,returning_provider=outer,
                generate_paths=routes,failure_paths=failure,strict_verus_obligations=count,semantic_controls=negative,native=native,
                result=dict(output_blocks=[1,2,3],next_key_blocks=[4,5],next_counter_block=6,big_endian_counter_bits=128,
                    fixed_key_aes_injectivity_required=True,unconditional_iid_48_bytes=False,
                    maximum_returning_attempts_without_uniformity=100,zero_restart_possible_on_supported_import=False,
                    positive_scalars_missing=True,unreachable_example=1,scalar_mass_uniform_over_reachable_support_only=True,
                    alphabet_blocks=b,supported_triples=total,over_range_triples=o,accepted_scalars=accepted,
                    single_fresh_uniform_distinct_distance="(3*B-2)/B^2",waiting_probability="(O/T)^n for n<=99; zero thereafter",
                    complete_exhaustion_probability="(O/T)^99 from draw 100",complete_exhaustion_bound_bits=28512),
                premises=["Reached initialized AES-256 CTR_DRBG with no additional input, 48-byte output and separate valid live storage.",
                          "Old ECB and CTR contexts use the stored key; successful scoped EVP block calls implement AES and rekey the specified context.",
                          "The three output blocks use one injective block map for the support theorem; failure propagation uses framed native helpers.",
                          "Exact probabilities additionally require uniform ordered distinct triples conditional on each live prefix and complete returning imports."],
                scope=dict(proves_seed_quality=False,proves_real_PRP_advantage=False,proves_causal_reseed_law=False,
                           proves_wall_clock_termination=False,proves_failure_rollback=False,proves_operator_release=False))


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source",type=Path,default=ROOT)
    for key in ("elf","verus","z3","clang","lld","qemu","work"):p.add_argument("--"+key,type=Path,required=True)
    p.add_argument("--check",action="store_true")
    args=p.parse_args()
    with tempfile.TemporaryDirectory(dir=args.work) as path:r=verify(args,Path(path))
    out=json.dumps(r,sort_keys=True,indent=2)+"\n"
    if args.check:
        require(out==(HERE/"evidence.json").read_text(),"different CTR state receipt")
        print("Verified the native six-block transition and retained-scalar support.")
    else:print(out,end="")


if __name__=="__main__":main()
