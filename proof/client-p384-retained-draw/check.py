#!/usr/bin/env python3
"""Replay the finite source law and the linked private CTR dispatch."""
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
LEAF=Path("proof/client-p384-retained-draw")
ROOT=HERE.parents[1]
CLIENT="4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
REV="984584d05b04b3012ecb52ed03c71751a395fee9"
DRAW="proof/client-p384-native-blinding/evidence.json"
RESERVE="proof/client-p384-blinding-reserve/evidence.json"
PARENTS={DRAW:"9c7314c064a994fb770dbb5fb6260b7c72f1345b882aaff6e9f76c56d936159d",
         RESERVE:"85eb23547a343fc0a19c2e58d374477a0f361908b659f5cb2ad19ffc10eadbc0"}


def require(ok,reason):
    if not ok:raise ValueError(reason)


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def stage(verus,work,articles,mutation=None):
    for name,source in articles.items():
        (work/name).write_bytes(source.encode())
    path=work/"main.rs"
    path.write_text("mod history; mod law; mod conditional; fn main() {}\n")
    run=subprocess.run([verus,"--crate-type","lib","--num-threads","1","--triggers-mode","silent",
                        "--rlimit","25","--no-cheating",path],cwd=work,text=True,capture_output=True,timeout=180)
    m=re.search(r"verification results:: (\d+) verified, (\d+) errors?",run.stdout+run.stderr)
    require(m is not None,"missing verifier report: "+run.stderr[-900:])
    count,errors=map(int,m.groups())
    if mutation:
        require(run.returncode!=0 and errors>0 and ("postcondition not satisfied" in run.stderr or
                "assertion failed" in run.stderr) and mutation in run.stderr,"wrong semantic rejection: "+run.stderr[-1800:])
    else:require(run.returncode==errors==0 and count==37,"strict Verus replay: "+run.stderr[-1450:])
    return count


def controls(args,raw,work,articles):
    from provider import wrapper
    from execution import Slice
    out={}
    for title,name,old,new,claim in (
        ("compare_the_hundredth","law.rs","if k==99 { Outcome::Unscaled(i) }","if k==100 { Outcome::Unscaled(i) }","next(k,i,x)=="),
        ("drop_unexamined_word","law.rs","else {alphabet()*power(over_count(),(99-k) as nat)}",
         "else {power(over_count(),(99-k) as nat)}","mass(n,k,Score::Exhausted)=="),
        ("charge_capped_bytes","conditional.rs","before is Waiting && before->Waiting_0<99",
         "before is Waiting && before->Waiting_0<=99","viewed(h,i+1,Meter::Retained(y))==")):
        source=articles[name]
        require(source.count(old)==1,"ambiguous mutation")
        # Replay the changed theorem and its verbatim dependencies. Stopping
        # before later consumers keeps false intermediate interfaces out of
        # unrelated subproofs; the positive crate always includes both articles.
        selected=articles|{name:source.replace(old,new)}
        if title=="compare_the_hundredth":
            boundary="pub proof fn real_prefix("
        elif title=="drop_unexamined_word":
            boundary="// A finite-horizon upper bound"
        else:
            boundary="// Sum the original transition"
        require(selected["law.rs"].count(boundary)==1,"unique law control boundary")
        selected["law.rs"]=selected["law.rs"].split(boundary)[0]+"} // verus!\n"
        if title=="charge_capped_bytes":
            cut="pub proof fn population_step("
            require(selected["conditional.rs"].count(cut)==1,"unique conditional control boundary")
            selected["conditional.rs"]=selected["conditional.rs"].split(cut)[0]+"} // verus!\n"
        else:selected["conditional.rs"]=""
        stage(args.verus,work,selected,claim)
        out[title]="failed source postcondition or assertion"
    segments=Slice(raw,0x444eac).segments
    for title,pc,original,new,route,claim in (
            ("lose_private_block_length",0x444ff0,0xaa1a03e2,0xaa1f03e2,"success","x2 at"),
            ("normalize_rejected_generation_to_success",0x445008,0x340002c0,0xd503201f,"generator failure","x0 at")):
        [offset]=[o+pc-a for a,_,o,n,f in segments if f==5 and a<=pc<a+n]
        require(struct.unpack_from("<I",raw,offset)[0]==original,"original native control opcode")
        copy=bytearray(raw);struct.pack_into("<I",copy,offset,new)
        try:wrapper(bytes(copy),route)
        except ValueError as e:require(str(e).startswith(claim),f"{title}: {e}")
        else:raise ValueError("native substitution survived")
        out[title]=hex(pc)
    return out


def ctr_table_symbol(image):
    """Select the data symbol (the repository's machine-symbol reader lists functions)."""
    sections=struct.unpack_from("<Q",image,40)[0]
    stride,count=struct.unpack_from("<HH",image,58)
    headers=[struct.unpack_from("<IIQQQQIIQQ",image,sections+stride*j) for j in range(count)]
    found=[]
    for _,kind,_,_,off,size,strings,_,_,entsize in headers:
        if kind!=2:continue
        names=headers[strings];text=image[names[4]:names[4]+names[5]]
        for pos in range(off,off+size,entsize):
            name,info,_,_,addr,width=struct.unpack_from("<IBBHQQ",image,pos)
            if info&15==1 and text[name:text.index(0,name)]==b"ossl_drbg_ctr_functions":
                found.append((addr,width))
    require(found==[(0x5e68f8,272)],"original CTR method registration symbol")
    return found[0]


def check(args,work):
    import capstone,triton
    root=args.source.resolve()
    sys.path[:0]=[str(root/"proof"/n) for n in ("client-p384-signature-input","client-p384-field-add",
                    "client-cose-signature","nsm-issuer","client-p384")]
    from provider import wrapper,TABLE
    from archive import run as archive
    from dispatch import integration
    require(sha(args.elf)==CLIENT,"different trusted client ELF")
    for path,pin in PARENTS.items():require(sha(root/path)==pin,"different parent "+path)
    native,reserve=[json.loads((root/p).read_bytes()) for p in PARENTS]
    require(all(e["client_sha256"]==CLIENT and e["source_revision"]==REV for e in (native,reserve)),"parent client")
    require(native["capture"]["bytes"]==48 and native["capture"]["private_call"]=="0x3ac6b0" and
            native["strict_verus_obligations"]==12 and native["range_step"]["exhausted"]["comparison_calls"]==0 and
            reserve["storage"]["draw_destination_growth_requests"]==0,"parent native retry or workspace interface")
    pins=native["tools_sha256"]
    tools={k:getattr(args,k) for k in ("verus","z3","clang","lld","qemu")}
    tools.update({k:args.verus.parent/k for k in ("rust_verify","vstd.vir")})
    tools.update(capstone=Path(capstone._cs._name),triton=Path(triton.__file__))
    tools.update({p.name:p for p in Path(triton.__file__).with_name("triton_library.libs").iterdir() if p.is_file()})
    for k,f in tools.items():require(sha(f)==pins[k],"different "+k)
    history="proof/client-p384-native-blinding/history.rs"
    require(sha(root/history)==native["inputs_sha256"][history],"changed native transition")
    articles={"history.rs":(root/history).read_text(),"law.rs":(HERE/"law.rs").read_text(),
              "conditional.rs":(HERE/"conditional.rs").read_text()}
    complete=work/"positive"; complete.mkdir()
    count=stage(args.verus,complete,articles)
    raw=args.elf.read_bytes(); symbols,_=integration.native.elf.machine.symbols(raw)
    linked={}
    for name in ("EVP_RAND_generate","evp_rand_generate_locked","OSSL_PARAM_construct_size_t","ossl_drbg_ctr_functions",
                 "drbg_ctr_get_ctx_params","ossl_drbg_lock","ossl_drbg_unlock","drbg_ctr_generate_wrapper","ossl_prov_drbg_generate"):
        if name=="ossl_drbg_ctr_functions":pc,n=ctr_table_symbol(raw)
        else:
            [rec]=[s for s in symbols if s["symbol"]==name];pc,n=rec["address"],rec["size"]
        content=integration.native.elf._linked_data(raw,pc,n,6 if name=="ossl_drbg_ctr_functions" else 5)
        linked[name]=[hex(pc),n,hashlib.sha256(content).hexdigest()]
    require(linked["EVP_RAND_generate"]==native["linked_symbols"]["EVP_RAND_generate"],"wrong same private entry")
    routes={r:wrapper(raw,r) for r in ("success","generator failure","parameter failure","zero maximum")}
    observations=archive(args,root,work,CLIENT)
    for cpu,rows in observations.items():
        require([r["input_sha256"] for r in rows]==[r["input_sha256"] for r in reserve["native"][cpu]],"different archived inputs")
    require(observations["max"]==observations["cortex-a53"],"archived CPU disagreement")
    bad=work/"controls";bad.mkdir()
    neg=controls(args,raw,bad,articles)
    d=2**384;p=int(native["field_hex"],16);m=d-p
    # Exact integer comparisons, including the tight integral bit exponent.
    h=m+1
    require(h<<255<d and h<<256>d,"positive horizon tail exponent")
    require(h**99<<25343<d**99 and h**99<<25344>d**99,"all-horizons exhaustion exponent")
    inputs={}
    for mod in tuple(sys.modules.values()):
        filename=getattr(mod,"__file__",None)
        if filename and filename.endswith(".py"):
            path=Path(filename).resolve()
            if path.is_relative_to(root):inputs[str(path.relative_to(root))]=sha(path)
    for name in (history,"proof/client-p384-blinding-reserve/observations.py","proof/client-p384/vectors.py",
                 "proof/client-p384/fixture.S","experiments/arm64-client/profiles.json","tee/nitro/aws-root.der",
                 "tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin"):
        inputs[name]=sha(root/name)
    for name in ("README.md","check.py","provider.py","archive.py","law.rs","conditional.rs"):
        inputs[str(LEAF/name)]=sha(HERE/name)
    return dict(schema=1,client_sha256=CLIENT,source_revision=REV,parents_sha256=PARENTS,inputs_sha256=inputs,
                tools_sha256={k:pins[k] for k in tools},linked=linked,private_call=native["capture"]["private_call"],
                private_ctr={str(k):[hex(offset),hex(ptr)] for k,(offset,ptr) in TABLE.items()},native_routes=routes,
                law=dict(alphabet_hex=hex(d),field_hex=hex(p),over_range_count_hex=hex(m),maximum_compared=99,
                    finite_uniform_given_retention=True,waiting_bound="((D-p+1)/D)^n",waiting_bits_per_draw=255,
                    earliest_exhaustion_draw=100,earliest_exhaustion_probability="((D-p)/D)^99",
                    exhaustion_bound_all_finite_horizons="((D-p+1)/D)^99",exhaustion_upper_bound_bits=25343,
                    equal_retained_pair_needs_only_equal_eligible_byte_mass=True,allows_returned_failures_in_weaker_laws=True),
                law_premises=["Uniform complete 48-byte imports conditional on each still-live prefix for the exact law.",
                              "Alternatively, the specified pair of original byte encodings has equal incoming mass at each eligible ordinal for retained equality.",
                              "Alternatively, live zero-or-over-range import mass satisfies the supplied conditional upper bound for the waiting tail."],
                provider_premises=["Selected CTR method slots, live framed provider context and disjoint output and stack.",
                                   "Successful max_request lookup with maximum >=48 for the one-block route; successful provider writes all 48 bytes."],
                scope=dict(proves_seed_quality=False,proves_unconditional_provider_return=False,
                           proves_deployment_entropy=False,proves_wall_clock_bound=False,proves_operator_release=False),
                strict_verus_obligations=count,native=observations,semantic_controls=neg)


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--source",type=Path,default=ROOT)
    for k in ("elf","verus","z3","clang","lld","qemu","work"):p.add_argument("--"+k,type=Path,required=True)
    p.add_argument("--check",action="store_true")
    args=p.parse_args()
    with tempfile.TemporaryDirectory(dir=args.work) as tmp:report=check(args,Path(tmp))
    text=json.dumps(report,indent=2,sort_keys=True)+"\n"
    if args.check:
        require(text==(HERE/"evidence.json").read_text(),"different retained-draw receipt")
        print("Verified the private generator handoff and finite P-384 sampling laws.")
    else:print(text,end="")


if __name__=="__main__":main()
