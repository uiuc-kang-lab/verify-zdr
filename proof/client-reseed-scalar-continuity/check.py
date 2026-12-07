#!/usr/bin/env python3
"""Replay a native post-reseed state handoff and deterministic P-384 sampler support."""
import argparse
import hashlib
import importlib.util
import inspect
import json
from pathlib import Path
import re
import struct
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
LEAF="proof/client-reseed-scalar-continuity/"
PINS={
    "client-drbg-ctr-stream":"3852c0396362cda1257348cd00fef86a32132421329a25bfe94f7bcd109541b3",
    "client-ctr-post-reseed-law":"3017a113256eb528886d7c6adef11a75036a68dfb651cd0c6dd3074700119bd4",
    "client-ctr-reseed-transition":"a6ff86efa8b18bc21a578ca955dafd8818f8baf73d37a9557e25012c67d11bd0",
    "client-ctr-block-state":"f13c60c0106fb8b769027792d3a9036c007d3f2640417e959ac3a96eaf96bc9a",
    "client-p384-retained-draw":"53f41aae60767e032b07550bef8801b4361651349656e94cff70f5eaa669c1af",
    "client-p384-native-blinding":"9c7314c064a994fb770dbb5fb6260b7c72f1345b882aaff6e9f76c56d936159d"}
CLIENT="4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"


def require(pred,msg):
    if not pred:raise ValueError(msg)


def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()


def load(name,path):
    spec=importlib.util.spec_from_file_location(name,path)
    module=importlib.util.module_from_spec(spec);spec.loader.exec_module(module)
    return module


def strict(verus,root,work):
    stage=work/"strict";stage.mkdir()
    modules={"history":root/"proof/client-p384-native-blinding/history.rs","law":root/"proof/client-p384-retained-draw/law.rs",
             "support":root/"proof/client-ctr-block-state/support.rs","scalar":HERE/"scalar.rs"}
    for unit,path in modules.items():(stage/(unit+".rs")).write_bytes(path.read_bytes())
    main=stage/"main.rs";main.write_text("mod history; mod law; mod support; mod scalar;\n")
    command=[verus,"--crate-type","lib","--num-threads","1","--triggers-mode","silent"]
    def run(options):
        p=subprocess.run([*command,*options,main],cwd=stage,text=True,capture_output=True,timeout=180)
        log=p.stdout+p.stderr
        m=re.search(r"verification results:: (\d+) verified, (\d+) errors?",log)
        require(m,"missing Verus result: "+log[-500:])
        return p.returncode,log,int(m[1]),int(m[2])
    code,log,n,errors=run(["--no-cheating"])
    require(code==errors==0 and n>=40 and "partial verification" not in log,"incomplete strict proof: "+log[-800:])
    controls={}
    for label,target,old,new in (("stop one draw early","stopped","history::attempts(h)<=100","history::attempts(h)<=99"),
                 ("exclude smallest allowed triple","source","history::big_endian(o.a+o.b+o.c)>=support::b()+2",
                  "history::big_endian(o.a+o.b+o.c)>=support::b()+3")):
        text=modules["scalar"].read_text();require(text.count(old)==1,"mutation placement")
        (stage/"scalar.rs").write_text(text.replace(old,new))
        ret,diagnostic,_,count=run(["--verify-only-module","scalar","--verify-function","*"+target])
        require(ret!=0 and count>0 and "postcondition not satisfied" in diagnostic and "scalar.rs:" in diagnostic
                and "resource limit" not in diagnostic and "timed out" not in diagnostic,"misdirected Verus control "+label)
        controls[label]="rejected postcondition"
    return n,{name:sha(path) for name,path in modules.items()},controls


def negative(raw,numeric):
    import continuity,permutation
    from execution import Slice
    out={}
    def rejected(check,diagnostic,label,where):
        try:check()
        except ValueError as e:require(str(e).startswith(diagnostic),"unexpected control "+label+": "+str(e))
        else:raise ValueError("accepted control "+label)
        out[label]=where
    seg=Slice(raw,0x4ef6fc).segments
    for label,pc,old,new,prove,prefix in (
            ("reseed tail replaces CTR with ECB handle",0x4f2c50,0xf9400660,0xf9400260,continuity.tails,"x0 at step"),
            ("parent epoch overwrites child state pointer",0x4f037c,0xb900da60,0xb900f260,continuity.across,"native write escapes"),
            ("cleanse retains nonzero seed data",0x41f0c0,0xf800841f,0xf8008401,continuity.across,"all seed bytes cleansed"),
            ("use wrong EVP for first post-reseed IV",0x4f21b8,0xf9400740,0xf9400340,continuity.across,"x0 at step"),
            ("discard return from parent epoch query",0x4f037c,0xb900da60,0xb900da7f,continuity.across,"same parent epoch")):
        [off]=[o+pc-va for va,_,o,n,flags in seg if flags==5 and va<=pc<va+n]
        require(struct.unpack_from("<I",raw,off)[0]==old,"changed control pc "+label)
        arr=bytearray(raw);struct.pack_into("<I",arr,off,new)
        rejected(lambda:prove(bytes(arr)),prefix,label,hex(pc))
    rejected(lambda:permutation.prove(numeric,table=bytes([permutation.SBOX[1]])+permutation.SBOX[1:]),
             "AES substitution must","collapse two actual S-box outputs","finite inverse")
    rejected(lambda:permutation.prove(numeric,coeffs=(14,11,13,8)),
             "inverse byte lacks","remove an inverse-column coefficient","arbitrary-input inverse")
    return out


def replay(args,root,work):
    parents={};parent_hashes={}
    for name,pin in PINS.items():
        path="proof/"+name+"/evidence.json";require(sha(root/path)==pin,"different predecessor "+name)
        parents[name]=json.loads((root/path).read_bytes());parent_hashes[path]=pin
    stream=parents["client-drbg-ctr-stream"];draw=parents["client-p384-native-blinding"];retained=parents["client-p384-retained-draw"]
    require(sha(args.elf)==CLIENT and all(v["client_sha256"]==CLIENT and v["source_revision"]==stream["source_revision"]
                for v in parents.values()),"unmatched ARM64 verifier or source")
    dirs=("client-reseed-aes-physical","client-drbg-ctr-stream","client-ctr-post-reseed-law","client-ctr-reseed-transition",
          "client-ctr-block-state","client-p384-native-blinding","client-p384-signature-input","client-p384-field-add",
          "client-cose-signature","nsm-issuer","client-p384")
    sys.path[1:1]=[str(root/"proof"/n) for n in dirs]
    import capstone,triton
    from dispatch import integration
    import continuity,blocks,draw as consumer,permutation
    archive=load("whole_source_signature",HERE/"archive.py")
    physical=load("known_physical_bytes",root/"proof/client-reseed-aes-physical/fixtures.py")
    rand=load("returning_rand",root/"proof/client-p384-retained-draw/provider.py")
    tools={name:getattr(args,name) for name in ("verus","clang","lld","qemu")}
    tools.update({n:args.verus.parent/n for n in ("rust_verify","vstd.vir","z3")})
    tools["capstone"]=Path(capstone._cs._name);tools["triton"]=Path(inspect.getfile(triton))
    for p in tools["triton"].with_name("triton_library.libs").iterdir():
        if p.is_file():tools[p.name]=p
    pins={n:sha(p) for n,p in tools.items()}
    require(all(any(v.get("tools_sha256",{}).get(n)==x for v in parents.values()) for n,x in pins.items()),"different proof tools")
    raw=args.elf.read_bytes();symbols,_=integration.native.elf.machine.symbols(raw);linked={}
    for name in ("ECDSA_do_verify","ossl_ecdsa_simple_verify_sig","ossl_ec_wNAF_mul","drbg_ctr_reseed","drbg_ctr_generate",
                 "ossl_prov_drbg_reseed","OPENSSL_cleanse","CRYPTO_secure_clear_free","ossl_drbg_get_ctx_params","BN_bin2bn",
                 "EVP_CipherInit_ex","EVP_CipherUpdate"):
        [entry]=[r for r in symbols if r["symbol"]==name];pc,n=entry["address"],entry["size"]
        linked[name]=dict(pc=hex(pc),bytes=n,sha256=hashlib.sha256(integration.native.elf._linked_data(raw,pc,n,5)).hexdigest())
    left=permutation.prove(physical.Numeric)
    tail=continuity.tails(raw);across={str(lock):continuity.across(raw,lock) for lock in (False,True)}
    frames={case:continuity.stable_stream(raw,case) for case in blocks.CLASSES}
    rand_result=rand.wrapper(raw,"success")
    imported=consumer.draw(raw,"success")
    ranges={k:consumer.range_step(raw,k) for k in draw["range_step"]}
    require(rand_result==retained["native_routes"]["success"] and imported==draw["private_draw"]["success"]
            and ranges==draw["range_step"],"different measured output or range continuation")
    n,modulepins,vcontrols=strict(args.verus,root,work)
    runs=archive.run(args,root,work,CLIENT)
    require(all([r["input_sha256"] for r in runs[k]]==[r["input_sha256"] for r in stream["native_archives"][k]]
                for k in ("max","cortex-a53")),"different real signature fixtures")
    controls=negative(raw,physical.Numeric)|vcontrols
    inputs={}
    for mod in tuple(sys.modules.values()):
        name=getattr(mod,"__file__","")
        if name and name.endswith(".py"):
            p=Path(name).resolve()
            if p.is_relative_to(root):inputs[str(p.relative_to(root))]=sha(p)
    for name in ("proof/client-p384-blinding-reserve/observations.py","proof/client-p384/fixture.S","proof/client-p384/vectors.py",
                 "proof/client-p384-retained-draw/provider.py","proof/client-reseed-aes-physical/fixtures.py",
                 "proof/client-p384-native-blinding/history.rs","proof/client-p384-retained-draw/law.rs","proof/client-ctr-block-state/support.rs",
                 "tee/nitro/aws-root.der","tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin","experiments/arm64-client/profiles.json"):
        inputs[name]=sha(root/name)
    for name in ("check.py","continuity.py","permutation.py","archive.py","scalar.rs","README.md"):inputs[LEAF+name]=sha(HERE/name)
    return dict(schema="selected-native-reseed-scalar-continuity-v1",client_sha256=CLIENT,source_revision=stream["source_revision"],
                parents_sha256=parent_hashes,inputs_sha256=inputs,tools_sha256=pins,linked=linked,staged_modules_sha256=modulepins,
                strict_verus_obligations=n,left_inverse=left,reseed_tail=tail,state_handoff=across,split_stream_frames=frames,
                native_private_return=rand_result,native_import=imported,native_range=ranges,archived=runs,semantic_controls=controls,
                result=dict(schedules_preserved_bytes_each=244,first_counter_offset=1,cleansed_seed_bytes=32,
                            distinct_output_blocks=3,smallest_possible_import_lower_bound=2**128+2,returning_attempt_cap=100,
                            comparison_eligible_imports=99,common_raw_AES_key_required_for_scalar_bound=False,
                            common_physical_schedule_within_draw=True,permutation_assumption=False),
                scope=dict(default_contexts_and_ARM_method_tables=True,owned_separate_live_objects=True,
                           returning_parent_seed=True,clock_gettime_writes_its_timespec_only=True,
                           ordinary_free_preserves_other_live_objects=True,successful_returning_reseed=True,
                           initial_cipher_object_construction=False,global_schedule_lifetime=False,
                           arbitrary_byte_fragment_or_fallback=False,entropy_law=False,ideal_cipher_probability=False,
                           liveness_or_signature_success_from_draw=False,operator_release=False))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    for n in ("elf","verus","qemu","clang","lld"):p.add_argument("--"+n,type=Path,required=True)
    p.add_argument("--source",type=Path,default=HERE.parents[1]);p.add_argument("--work",type=Path)
    m=p.add_mutually_exclusive_group(required=True);m.add_argument("--check",type=Path);m.add_argument("--output",type=Path)
    a=p.parse_args()
    with TemporaryDirectory(dir=a.work,prefix="reseed-scalar-") as d:r=replay(a,a.source.resolve(),Path(d))
    data=(json.dumps(r,indent=2,sort_keys=True)+"\n").encode()
    if a.output:a.output.write_bytes(data)
    else:require(a.check.read_bytes()==data,"different native scalar continuity receipt")
    print(f"{r['strict_verus_obligations']} strict obligations, {r['left_inverse']['inverted_substitutions']} inversions, "
          f"{sum(len(s) for s in r['archived'].values())} native calls, {len(r['semantic_controls'])} rejected controls")
