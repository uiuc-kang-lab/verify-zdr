#!/usr/bin/env python3
"""Verify the selected primary generator's original Linux seed-source path."""
import argparse
import hashlib
import inspect
import json
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
LEAF="proof/client-ctr-primary-source/"
CLIENT="4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
PARENTS={"client-ctr-parent-seed":"f0c93043c36ac8330aaf749005a454eb87ec70a4519a5ab420d4ff0ceeca66bd",
         "client-ctr-instantiate":"ea8220ad9515dd64a70a1a097d6a227985d1c08cf09304198ce7160d1e519b61"}

def require(ok, message):
    if not ok:raise ValueError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def strict(verus, work):
    source=(HERE/"law.rs").read_text()
    path=work/"law.rs"
    def check(content,extra):
        path.write_text(content)
        proc=subprocess.run([verus,"--crate-type","lib","--num-threads","1","--triggers-mode","silent",
                            "--out-dir",work,*extra,path],cwd=work,capture_output=True,text=True,timeout=120)
        log=proc.stdout+proc.stderr
        m=re.search(r"verification results:: (\d+) verified, (\d+) errors?",log)
        require(m,"missing Verus result: "+log[-1000:])
        return proc.returncode,int(m[1]),int(m[2]),log
    c,n,e,log=check(source,["--no-cheating"])
    require(c==e==0 and n>=10 and "partial verification" not in log,"incomplete strict proof")
    out={}
    for name,old,new,fn in (
            ("understate maximum returning syscalls","steps.len() <= 144","steps.len() <= 143","direct_bound"),
            ("forget inverse address when pricing seed","mass(xs,addr,mix(value,addr),false)","mass(xs,addr,value,false)","fixed_address_mass")):
        require(source.count(old)==1,"ambiguous strict mutation")
        c,_,e,l=check(source.replace(old,new),["--verify-function","*"+fn,"--verify-root"])
        require(c and e and "postcondition not satisfied" in l and "law.rs:" in l
                and "resource limit" not in l and "timed out" not in l,"wrong mathematical rejection: "+l[-900:])
        out[name]="rejected postcondition"
    return dict(obligations=n,mutations=out)

def replay(a,root,work):
    parents={}
    for name,pin in PARENTS.items():
        p=root/"proof"/name/"evidence.json"
        require(sha(p)==pin,"changed mathematical or native parent "+name)
        parents[name]=json.loads(p.read_bytes())
    initial=parents["client-ctr-instantiate"]
    prior=parents["client-ctr-parent-seed"]
    require(sha(a.elf)==CLIENT==prior["client_sha256"]==initial["client_sha256"]
            and prior["source_revision"]==initial["source_revision"],"different binary/source identity")
    sys.path[1:1]=[str(root/"proof"/d) for d in ("client-ctr-instantiate","client-p384-signature-input",
          "client-p384-field-add","client-cose-signature","nsm-issuer","client-p384")]
    import capstone,triton
    import archived_boot,bootstrap,collection,controls
    from dispatch import integration
    tools={k:getattr(a,k) for k in ("qemu","clang","lld","verus")}
    tools.update({k:a.verus.parent/k for k in ("z3","rust_verify","vstd.vir")})
    tools.update(capstone=Path(capstone._cs._name),triton=Path(inspect.getfile(triton)))
    for p in tools["triton"].with_name("triton_library.libs").iterdir():
        if p.is_file():tools[p.name]=p
    toolpins={k:sha(p) for k,p in tools.items()}
    require(all(prior["tools_sha256"].get(k)==v for k,v in toolpins.items()),"changed proof/fixture tool")
    raw=a.elf.read_bytes()
    syms,_=integration.native.elf.machine.symbols(raw)
    linked={}
    for n in ("seed_src_new","seed_src_instantiate","seed_src_get_ctx_params","seed_get_seed","ossl_rand_pool_new",
              "ossl_pool_acquire_entropy","ossl_rand_pool_add_begin","ossl_rand_pool_add_end","rand_pool_grow",
              "ossl_rand_pool_entropy_available","ossl_rand_pool_adin_mix_in","ossl_rand_pool_detach","seed_clear_seed",
              "ossl_prov_drbg_instantiate","get_entropy","get_parent_strength","drbg_ctr_instantiate","syscall","__syscall_ret"):
        [z]=[z for z in syms if z["symbol"]==n]
        pc,size=z["address"],z["size"]
        data=integration.native.elf._linked_data(raw,pc,size,5)
        linked[n]=dict(pc=hex(pc),bytes=size,sha256=hashlib.sha256(data).hexdigest())
    ready={c:bootstrap.seed_source(raw,c) for c in ("ready","has parent","allocation failure")}
    init={c:bootstrap.boot(raw,c) for c in ("issued","algorithm refusal","pool allocation failure","buffer allocation failure")}
    steps={c:collection.run(raw,c) for c in collection.CASES}
    # The frozen algorithm theorem is parametric in all 384 input bits. Check its
    # executable, source statement and exact entry ABI against this reached boundary.
    article="proof/client-ctr-instantiate/instance.py"
    algorithm=initial["linked_personalization"]
    require(sha(root/article)==initial["inputs_sha256"][article] and
            linked["drbg_ctr_instantiate"]["sha256"]==initial["linked"]["drbg_ctr_instantiate"]["sha256"]
            and algorithm["returned"]==1 and algorithm["parent_seed_bytes"]==48
            and algorithm["nonce_bytes"]==0 and algorithm["personalization_bytes"]==29
            and algorithm["linked_personalization"] and initial["scope"]["symbolic_seed_and_personalization"],
            "different verified initial AES/DF method")
    law=strict(a.verus,work)
    controls_checked=controls.run(raw)
    observed=archived_boot.run(a,root,work,CLIENT)
    for cpu in ("cortex-a53","max"):
        require([r["input_sha256"] for r in observed[cpu]]==[r["input_sha256"] for r in prior["archived"][cpu]],"changed archive")
    inputs={}
    for module in tuple(sys.modules.values()):
        name=getattr(module,"__file__","")
        if name and name.endswith(".py"):
            p=Path(name).resolve()
            if p.is_relative_to(root):inputs[str(p.relative_to(root))]=sha(p)
    for name in ("proof/client-p384/fixture.S","proof/client-p384/vectors.py","proof/client-p384-blinding-reserve/observations.py",
               "tee/nitro/aws-root.der","tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin","experiments/arm64-client/profiles.json"):
        inputs[name]=sha(root/name)
    for name in ("README.md","check.py","bootstrap.py","collection.py","archived_boot.py","controls.py","law.rs"):
        inputs[LEAF+name]=sha(HERE/name)
    return dict(schema="selected-primary-seed-source-v1",client_sha256=CLIENT,source_revision=prior["source_revision"],
        parents_sha256={"proof/"+n+"/evidence.json":p for n,p in PARENTS.items()},inputs_sha256=inputs,tools_sha256=toolpins,
        linked=linked,root_provider=ready,primary_boot=init,direct_iterations=steps,initial_AES_handoff=algorithm,
        strict_verus=law,semantic_controls=controls_checked,archived=observed,
        result=dict(seed_source_parent=None,fixed_source_strength_parameter=1024,primary_strength=256,
            requested_entropy_bits=384,pool_credit_bits_per_byte=8,allocation_bytes=48,
            linux_syscall=278,flags=0,maximum_direct_returning_calls=144,consecutive_no_progress_limit=3,
            raw_to_primary_seed="first eight bytes XOR uint64le(primary context address), remaining 40 unchanged",
            explicit_nonce_bytes=0,personalization_hex=bootstrap.DEFAULT.hex(),initial_generate_counter=1,
            archive_primary_epoch=2,three_blocks_distinct_in_child_seed=True),
        scope=dict(selected_seed_source_dispatch_and_live_contexts=True,ordinary_disjoint_allocations_and_clock=True,
             valid_linux_returns_and_ordered_reported_prefix_writes=True,weak_getentropy_unresolved=True,
             direct_fallback_handoff_checked=True,device_fallback_data_law=False,unbounded_or_blocking_syscall_termination=False,
             actual_kernel_entropy_quality=False,conditional_uniformity_of_raw_or_primary_seed=False,
             uniform_child_seed_or_AES_advantage=False,operator_release=False))

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for k in ("elf","qemu","clang","lld","verus"):parser.add_argument("--"+k,type=Path,required=True)
    parser.add_argument("--source",type=Path,default=HERE.parents[1])
    parser.add_argument("--work",type=Path)
    g=parser.add_mutually_exclusive_group(required=True)
    g.add_argument("--check",type=Path)
    g.add_argument("--output",type=Path)
    a=parser.parse_args()
    with TemporaryDirectory(prefix="primary-seed-",dir=a.work) as d:
        r=replay(a,a.source.resolve(),Path(d))
    data=(json.dumps(r,sort_keys=True,indent=2)+"\n").encode()
    if a.output:a.output.write_bytes(data)
    else:require(a.check.read_bytes()==data,"different primary seed-source receipt")
    print(f"{r['strict_verus']['obligations']} strict obligations, 7 original direct-loop cases, 12 archived signatures, "
          f"{len(r['semantic_controls'])+len(r['strict_verus']['mutations'])} rejected mutations")

if __name__=="__main__":
    main()
