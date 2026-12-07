#!/usr/bin/env python3
"""Replay the selected private generator's ready guard and nested parent seed transition."""
import argparse
import hashlib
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
LEAF=Path("proof/client-ctr-reseed-transition")
PARENT="proof/client-ctr-block-state/evidence.json"
FIRST="proof/client-ctr-first-return-law/evidence.json"
PINS={PARENT:"f13c60c0106fb8b769027792d3a9036c007d3f2640417e959ac3a96eaf96bc9a",
      FIRST:"80da3a553376b9b7c506891f4cb1602cab9dd2e3217769e87339475ef7dddc4a"}
CLIENT="4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def require(ok,msg):
    if not ok:raise ValueError(msg)


def verify(verus,work,source,negative=None):
    (work/"window.rs").write_text(source)
    opts=["--no-cheating"]
    run=subprocess.run([verus,"--crate-type","lib","--num-threads","1","--triggers-mode","silent",
                        *opts,"window.rs"],cwd=work,text=True,capture_output=True,timeout=90)
    log=run.stdout+run.stderr
    match=re.search(r"verification results:: (\d+) verified, (\d+) errors?",log)
    require(match is not None,"missing verifier result: "+log[-850:])
    count,errors=map(int,match.groups())
    if negative is None:
        require(run.returncode==errors==0 and count>=5 and "partial verification" not in log,"window proof "+log[-800:])
    else:
        require(run.returncode!=0 and errors and "window.rs:" in log and "resource limit" not in log and
                any(e in log for e in ("precondition not satisfied","postcondition not satisfied","assertion failed")),
                "unexpected negative result "+log[-900:])
    return count


def mutations(raw,work,args):
    from execution import Slice
    from guard import ready,prefix
    from entropy import constructor,nested
    segments=Slice(raw,0x4ef4cc).segments
    controls={}
    for name,pc,original,new,call,stem in (
        ("lose_fork_synchronization",0x4ef6a0,0xb900727a,0xd503201f,lambda b:ready(b,1,0,0,0,0),"fork id synchronized"),
        ("ignore_request_threshold",0x4ef6b8,0x1a9f375a,0xd503201f,lambda b:ready(b,0,1,0,0,0),"exact reseed guard"),
        ("ignore_parent_epoch",0x4ef6f0,0x1a9f075a,0xd503201f,lambda b:ready(b,0,0,0,1,0),"exact reseed guard"),
        ("generate_after_failed_reseed",0x4ef718,0x34000380,0xd503201f,lambda b:prefix(b,True,False),"pc"),
        ("lose_parent_additional_input",0x4ef458,0x52800106,0x52800006,lambda b:nested(b,"success"),"x6"),
        ("lose_published_seed_pointer",0x4ef464,0xf9000277,0xf900027f,lambda b:nested(b,"success"),"x1"),
        ("skip_generation_count_reset",0x4f0358,0xb900ba68,0xd503201f,lambda b:nested(b,"success"),"final generation count"),
        ("swap_reseed_constructor_slot",0x4f0598,0xa901e299,0xa901e699,constructor,"constructor reseed slot"),
    ):
        [off]=[o+pc-a for a,_,o,n,f in segments if f==5 and a<=pc<a+n]
        require(struct.unpack_from("<I",raw,off)[0]==original,"unexpected original word for "+name)
        changed=bytearray(raw);struct.pack_into("<I",changed,off,new)
        try:call(bytes(changed))
        except ValueError as error:
            require(str(error).startswith((stem+" at step","unproved "+stem+":")),name+" different diagnostic: "+str(error)[:230])
        else:raise ValueError("native mutation survived "+name)
        controls[name]=hex(pc)
    text=(HERE/"window.rs").read_text()
    for name,fn,old,new in (
        ("drop_last_request_of_99", "after_first_reseed","s.request_limit>=101","s.request_limit>=100"),
        ("allow_equality_at_request_threshold","threshold","count>=s.request_limit","count>s.request_limit"),
    ):
        require(text.count(old)==1,"ambiguous window mutation")
        verify(args.verus,work,text.replace(old,new),fn);controls[name]=fn
    return controls


def check(args,work):
    root=args.source.resolve()
    sys.path[:0]=[str(root/"proof"/n) for n in ("client-p384-signature-input","client-p384-field-add",
                    "client-cose-signature","nsm-issuer","client-p384")]
    import capstone,triton,guard,entropy,parameters,archive
    from dispatch import integration
    import clock
    for p,pin in PINS.items():require(sha(root/p)==pin,"different parent "+p)
    state=json.loads((root/PARENT).read_bytes());first=json.loads((root/FIRST).read_bytes())
    require(sha(args.elf)==CLIENT==state["client_sha256"]==first["client_sha256"] and
            state["source_revision"]==first["source_revision"] and first["experiment"]["reseeds"]==0,
            "different client or ideal experiment")
    data=args.elf.read_bytes()
    symbols,_=integration.native.elf.machine.symbols(data)
    linked={}
    for name in ("ossl_prov_drbg_generate","ossl_prov_drbg_reseed_unlocked","get_entropy","cleanup_entropy",
                 "get_parent_reseed_count","get_parent_strength","ossl_drbg_get_seed","ossl_drbg_clear_seed",
                 "ossl_prov_drbg_instantiate","drbg_ctr_new_wrapper","drbg_ctr_reseed","ctr_update","drbg_ctr_generate",
                 "OSSL_PARAM_construct_uint","drbg_ctr_get_ctx_params","CRYPTO_secure_clear_free","CRYPTO_secure_malloc"):
        [r]=[r for r in symbols if r["symbol"]==name];pc=r["address"];n=r["size"]
        linked[name]={"pc":hex(pc),"bytes":n,"sha256":hashlib.sha256(integration.native.elf._linked_data(data,pc,n,5)).hexdigest()}
    require(linked["ossl_prov_drbg_generate"]["sha256"]==state["linked"]["ossl_prov_drbg_generate"]["sha256"]
            and linked["drbg_ctr_generate"]["pc"]==state["constructor"]["target"],"changed native generation binding")
    paths={k:getattr(args,k) for k in ("verus","clang","lld","qemu")}
    paths.update({k:args.verus.parent/k for k in ("rust_verify","vstd.vir","z3")})
    paths["capstone"]=Path(capstone._cs._name);paths["triton"]=Path(inspect.getfile(triton))
    for lib in paths["triton"].with_name("triton_library.libs").iterdir():
        if lib.is_file():paths[lib.name]=lib
    bins={k:sha(p) for k,p in paths.items()}
    require(all(k in state["tools_sha256"] and state["tools_sha256"][k]==v for k,v in bins.items()),"different replay tool")
    guards=guard.all_ready(data)
    nested={key:entropy.nested(data,key) for key in entropy.CASES}
    entries=entropy.constructor(data)
    queries={f"{key}/{int(ok)}":parameters.query(data,key,ok) for key in ("strength","reseed_counter") for ok in (True,False)}
    handoffs={label:guard.prefix(data,*args_) for label,args_ in
              (("not due",(False,True)),("reseed success",(True,True)),("reseed failure",(True,False)),
               ("locked reseed failure",(True,False,True)))}
    strict=verify(args.verus,work,(HERE/"window.rs").read_text())
    controls=mutations(data,work,args)
    clock_vectors=clock.run(args,work,data)
    observed=archive.run(args,root,work,CLIENT)
    for cpu,rows in observed.items():
        require([r["input_sha256"] for r in rows]==[r["input_sha256"] for r in state["native"][cpu]["archives"]],
                "different original archived signature inputs")
    inputs={}
    for mod in tuple(sys.modules.values()):
        filename=getattr(mod,"__file__",None)
        if filename and filename.endswith(".py"):
            p=Path(filename).resolve()
            if p.is_relative_to(root):inputs[str(p.relative_to(root))]=sha(p)
    for p in ("proof/client-p384-blinding-reserve/observations.py","proof/client-p384/fixture.S","proof/client-p384/vectors.py",
              "experiments/arm64-client/profiles.json","tee/nitro/aws-root.der","tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin"):
        inputs[p]=sha(root/p)
    for name in ("README.md","check.py","guard.py","entropy.py","parameters.py","archive.py","clock.py","window.rs"):
        inputs[str(LEAF/name)]=sha(HERE/name)
    return dict(schema="client-native-reseed-v1",client_sha256=CLIENT,source_revision=state["source_revision"],
                parents_sha256=PINS,inputs_sha256=inputs,tools_sha256=bins,linked=linked,
                guard_paths=guards,handoffs=handoffs,parent_queries=queries,constructor=entries,
                nested_reseed=nested,native=observed,clock_native=clock_vectors,strict_verus_obligations=strict,semantic_controls=controls,
                result={"private_draw_bytes":48,"private_additional_bytes":0,"parent_seed_bytes_on_reseed":32,
                        "parent_generate_additional_bytes":8,"parent_generate_additional_value":"own parent object address",
                        "guard_components":["process ID mismatch","enabled unsigned request threshold",
                            "enabled signed time rollback or elapsed threshold","present parent query mismatch"],
                        "generation_after_failed_reseed":False,"reseed_success_count":1,"after_output_count":2,
                        "suffix_limit_for_99":101,"subsequent_requests":99,"native_claim_solvers":["Z3","Bitwuzla"]},
                scope={"private_child_ready_AES256":True,"selected_default_CTR_parent":True,
                       "scoped_parent_parameter_and_generation_replies":True,"scoped_child_ctr_update":True,
                       "real_entropy_quality":False,"proves_ideal_seed_freshness":False,"proves_operator_release":False,
                       "future_no_reseed_unconditional":False,"failed_algorithm_rollback":False,
                       "reseed_with_external_input":False})


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("elf","verus","qemu","clang","lld"):parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--source",type=Path,default=HERE.parents[1])
    parser.add_argument("--work",type=Path)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--output",type=Path)
    mode.add_argument("--check",type=Path)
    args=parser.parse_args()
    with TemporaryDirectory(dir=args.work,prefix="native-reseed-") as tmp:
        result=check(args,Path(tmp))
    raw=(json.dumps(result,sort_keys=True,indent=2)+"\n").encode()
    if args.output:args.output.write_bytes(raw)
    else:require(args.check.read_bytes()==raw,"different frozen native transition receipt")
    print(f"{len(result['guard_paths'])} ready paths, {len(result['nested_reseed'])} nested cases, "
          f"{result['strict_verus_obligations']} strict obligations, {len(result['semantic_controls'])} controls")


if __name__=="__main__":
    main()
