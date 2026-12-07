#!/usr/bin/env python3
"""Replay physical streaming AES-256, IV and key handoffs on the selected native 48-byte DRBG draw."""
import argparse
import hashlib
import inspect
import json
from pathlib import Path
import struct
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
LEAF=Path("proof/client-drbg-ctr-stream")
PHYSICAL="proof/client-reseed-aes-physical/evidence.json"
DRAW="proof/client-ctr-block-state/evidence.json"
PARENTS={PHYSICAL:"c4c5d1ee42844cf84e6f7a8bf0bdc8f5be6632e7785d945f86f55d1db54f59dd",
         DRAW:"f13c60c0106fb8b769027792d3a9036c007d3f2640417e959ac3a96eaf96bc9a"}
CLIENT="4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"


def require(ok,msg):
    if not ok:raise ValueError(msg)


def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()


def controls(raw):
    from execution import Slice
    import kernel,certificate,stream,refresh
    jobs=(
        ("reuse a wrong low word",0x3f28ac,0x1100050a,0x1100090a,lambda b:kernel.prove(b,False,3,True,certificate.Audit()),"incorrect FIPS CTR output"),
        ("discard first EOR3 result",0x3f270c,0xce012484,0xd503201f,lambda b:kernel.prove(b,True,3,False,certificate.Audit()),"incorrect FIPS CTR output"),
        ("lose low counter write",0x437a8c,0xb9000ee8,0xb9000eff,lambda b:stream.update(b,3,0,True),"next full big endian IV"),
        ("omit carry into high 96 bits",0x437abc,0x39002ee8,0xd503201f,lambda b:stream.update(b,3,1,True),"live segment starting counter"),
        ("supply wrong schedule slot",0x511aec,0xf9405803,0xf9405403,lambda b:stream.update(b,1,0,False),"x3 at step"),
        ("discard source IV copy",0x50daf4,0x940179ff,0xd503201f,lambda b:refresh.bind(b,False),"x0 at step"),
        ("force key-set flag clear",0x50db94,0x321d0108,0x121c7908,lambda b:refresh.rekey(b,5,False),"new key is marked usable"),
        ("duplicate SIMD save slot",0x3f1e28,0x6d022fea,0x6d012fea,lambda b:kernel.prove(b,True,1,False,certificate.Audit()),"saved pair ABI slot"),
    )
    segments=Slice(raw,kernel.BASE).segments;results={}
    for label,pc,old,new,check,reason in jobs:
        [off]=[o+pc-va for va,_,o,n,flags in segments if flags==5 and va<=pc<va+n]
        require(struct.unpack_from("<I",raw,off)[0]==old,"unexpected original instruction: "+label)
        changed=bytearray(raw);struct.pack_into("<I",changed,off,new)
        try:check(bytes(changed))
        except ValueError as e:require(str(e).startswith(reason),label+" unintended diagnostic: "+str(e))
        else:raise ValueError("accepted mutant "+label)
        results[label]=hex(pc)
    return results


def replay(args,work):
    root=args.source.resolve()
    for path,pin in PARENTS.items():require(sha(root/path)==pin,"different parent "+path)
    physical=json.loads((root/PHYSICAL).read_bytes());draw=json.loads((root/DRAW).read_bytes())
    require(sha(args.elf)==physical["client_sha256"]==draw["client_sha256"]==CLIENT,"different trusted client")
    require(physical["source_revision"]==draw["source_revision"],"different source revision")
    sys.path[1:1]=[str(root/"proof"/n) for n in ("client-reseed-aes-physical","client-p384-signature-input",
                                "client-p384-field-add","client-cose-signature","nsm-issuer","client-p384","client-ctr-block-state")]
    import capstone,triton,kernel,stream,refresh,observed,blocks,certificate,provider
    from dispatch import integration
    raw=args.elf.read_bytes()
    tools={n:getattr(args,n) for n in ("z3","clang","lld","qemu")}
    tools["capstone"]=Path(capstone._cs._name);tools["triton"]=Path(inspect.getfile(triton))
    for p in tools["triton"].with_name("triton_library.libs").iterdir():
        if p.is_file():tools[p.name]=p
    toolpins={n:sha(p) for n,p in tools.items()}
    require(all(physical["tools_sha256"].get(n)==v for n,v in toolpins.items()),"different native toolchain")
    symbols,_=integration.native.elf.machine.symbols(raw);linked={}
    for name,pc in (("EVP_CipherInit_ex",0x403844),("EVP_CipherUpdate",0x403850),("EVP_EncryptUpdate",0x403860),
         ("aes_v8_set_encrypt_key",0x3f09a0),("aes_v8_ctr32_encrypt_blocks",kernel.BASE),
         ("aes_v8_ctr32_encrypt_blocks_unroll12_eor3",kernel.FAST),("CRYPTO_ctr128_encrypt_ctr32",stream.CARRY),
         ("drbg_ctr_generate",blocks.ENTRY),("ossl_cipher_generic_einit",0x50da58),
         ("ossl_cipher_generic_stream_update",stream.UPDATE),("ossl_cipher_generic_get_ctx_params",0x50e80c),
         ("ossl_prov_cipher_hw_aes_ctr",0x4905c8),("ossl_cipher_hw_generic_ctr",stream.HW),("cipher_hw_aes_arm_initkey",0x4905f0)):
        [sym]=[r for r in symbols if r["symbol"]==name and r["address"]==pc];n=sym["size"]
        linked[name]=dict(pc=hex(pc),bytes=n,sha256=hashlib.sha256(integration.native.elf._linked_data(raw,pc,n,5)).hexdigest())
        for parent in (draw,physical):
            old=parent["linked"].get(name)
            if old:require(all(old[k]==v for k,v in linked[name].items()),"different native parent function")
    tables={str(hw):stream.selected_table(raw,hw) for hw in (False,True)}
    cores={};updates={};audits=[]
    for n in (1,2,3):
        for alias in (False,True):
            for fast in (False,True):
                a=certificate.Audit();audits.append(a)
                cores[f"{'eor3' if fast else 'base'}/{n}/{int(alias)}"]=kernel.prove(raw,fast,n,alias,a)
            for split in range(n+1):
                updates[f"{n}/{int(alias)}/{split}"]=stream.update(raw,n,split,alias)
    refreshes={str(c):refresh.bind(raw,c) for c in (False,True)}
    rekeys={f"{m}/{int(f)}":refresh.rekey(raw,m,f) for m in (1,5) for f in (False,True)}
    for mode,name in ((1,"ECB"),(5,"CTR")):
        for fast in (False,True):
            require(provider.install(raw,mode,fast)==physical["provider_installs"][f"{name}/{int(fast)}"],"different physical rekey postcondition")
    routes={}
    for case in blocks.CLASSES:
        route=blocks.generation(raw,case,True);require(route==draw["generate_paths"][case+"/df1"],"different incoming/outgoing state theorem")
        calls=route["calls"];widths=[int(c.split()[1]) for c in calls if c.startswith("CTR ")]
        require(calls==[c for n in widths for c in ("load IV","CTR "+str(n))]+["ECB 48","rekey ECB","rekey CTR"]
                and sum(widths)==48 and "48/disjoint" in physical["provider_updates"],"uncovered generator call")
        for n in widths:
            for split in range(n//16+1):
                pieces=updates[f"{n//16}/1/{split}"]["batches"]
                require(all(cores[f"{k}/{b}/1"]["blocks"]==b for k in ("base","eor3") for b in pieces),
                        "missing original CTR32 range")
        routes[case]=dict(calls=calls,output_bytes=48,ecb_state_blocks=[4,5,6])
    arithmetic=certificate.verify(audits,args.z3,work)
    traces=observed.run(args,root,work,CLIENT)
    for cpu,rows in traces.items():
        require([r["input_sha256"] for r in rows]==[r["input_sha256"] for r in physical["native_archives"][cpu]],"different source archive")
    known=observed.known_answers(args,work,HERE,linked,CLIENT)
    twice=observed.two_returns(args,root,work,raw,draw)
    neg=controls(raw)
    inputs={}
    for mod in tuple(sys.modules.values()):
        loc=getattr(mod,"__file__","")
        if loc and loc.endswith(".py"):
            p=Path(loc).resolve()
            if p.is_relative_to(root):inputs[str(p.relative_to(root))]=sha(p)
    for name in ("proof/client-p384-blinding-reserve/observations.py","proof/client-ctr-block-state/fixtures.py",
                 "proof/client-ctr-block-state/public.S","proof/client-p384/fixture.S","proof/client-p384/vectors.py",
                 "experiments/arm64-client/profiles.json","tee/nitro/aws-root.der","tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin"):
        inputs[name]=sha(root/name)
    for name in ("README.md","check.py","kernel.py","stream.py","refresh.py","observed.py","kat.S"):
        inputs[str(LEAF/name)]=sha(HERE/name)
    return dict(schema="selected-ready-ctr-drbg-stream-v1",parents_sha256=PARENTS,inputs_sha256=inputs,tools_sha256=toolpins,
                client_sha256=CLIENT,source_revision=physical["source_revision"],linked=linked,byte_certificate=arithmetic,
                feature_tables=tables,kernels=cores,provider_updates=updates,iv_refresh=refreshes,rekeys=rekeys,generator_routes=routes,
                native_archives=traces,sp800_38a=known,public_two_returns=twice,semantic_controls=neg,
                result=dict(ctr32_positive_blocks=[1,2,3],counter_bits=128,provider_schedule_offset=192,arm_kernel_variants=2,
                            ready_iv_width_cases=["cached 16","uncached -1"],return_bytes=48,
                            output_counter_offsets=[1,2,3],key_counter_offsets=[4,5],v_counter_offset=6,
                            same_key_installed_in_ecb_and_ctr=True),
                scope=dict(usable_existing_fetched_provider=True,fixed_AES256_width=True,aligned_whole_blocks=True,
                           callee_saved_simd_low_bits=64,entry_contexts_match_DRBG_key=True,live_owned_disjoint_state=True,
                           no_additional_input=True,arm_aes_capability=True,fast_kernel_requires_eor3=True,
                           arbitrary_partial_byte_stream=False,software_fallback=False,initial_context_lifetime=False,
                           real_to_ideal_AES=False,entropy_law=False,operator_release=False))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("elf","qemu","clang","lld","z3"):parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--source",type=Path,default=HERE.parents[1]);parser.add_argument("--work",type=Path)
    mode=parser.add_mutually_exclusive_group(required=True);mode.add_argument("--output",type=Path);mode.add_argument("--check",type=Path)
    args=parser.parse_args()
    with TemporaryDirectory(dir=args.work,prefix="ctr-stream-") as d:result=replay(args,Path(d))
    data=(json.dumps(result,sort_keys=True,indent=2)+"\n").encode()
    if args.output:args.output.write_bytes(data)
    else:require(args.check.read_bytes()==data,"different CTR stream receipt")
    print(f"{len(result['kernels'])} kernel paths, {len(result['provider_updates'])} EVP carry paths, "
          f"{result['byte_certificate']['universal_shapes']} SMT byte shapes, {len(result['semantic_controls'])} rejected mutations")
