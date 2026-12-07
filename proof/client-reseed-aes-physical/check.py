#!/usr/bin/env python3
"""Verify the reached AES-256 schedule, aligned ECB updates and original private-reseed handoff."""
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
LEAF=Path("proof/client-reseed-aes-physical")
PARENT="proof/client-ctr-post-reseed-law/evidence.json"
PIN="3017a113256eb528886d7c6adef11a75036a68dfb651cd0c6dd3074700119bd4"
CLIENT="4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"


def require(cond,msg):
    if not cond:raise ValueError(msg)


def sha(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()


def rejected(fn, prefix):
    try:fn()
    except ValueError as e:
        require(str(e).startswith(prefix),"unexpected negative control: "+str(e)[:210])
    else:raise ValueError("mutation accepted: "+prefix)


def mutations(raw,z3,work):
    import certificate as c, machine_aes as a, provider as p
    from execution import Slice
    seg=Slice(raw,a.EXPAND).segments
    controls={}
    for label,pc,old,new,check,stem in (
        ("wrong AES-256 SubWord operand",0x3f0b6c,0x4e1c0466,0x4e1c0486,lambda b:a.expand(b,c.Audit()),"native round-key schedule"),
        ("skip one-block MixColumns",0x3f0d20,0x4e286800,0xd503201f,lambda b:a.blocks(b,16,True,c.Audit()),"native encrypted blocks"),
        ("skip three-block second-lane MixColumns",0x3f113c,0x4e286821,0xd503201f,lambda b:a.blocks(b,48,False,c.Audit()),"native encrypted blocks"),
        ("lose key schedule object offset",0x490680,0x91030002,0x9102c002,lambda b:p.install(b,1,False),"x2 at step"),
        ("pass decrypt to hardware",0x511890,0x53010544,0x2a1f03e4,lambda b:p.update(b,16,True),"x4 at step"),
        ("discard EVP output length",0x4038dc,0xb9000268,0xb900027f,lambda b:p.update(b,48,False),"complete returned EVP output length"),
    ):
        [off]=[o+pc-va for va,_,o,n,flags in seg if flags==5 and va<=pc<va+n]
        require(struct.unpack_from("<I",raw,off)[0]==old,"different authentic instruction for "+label)
        data=bytearray(raw);struct.pack_into("<I",data,off,new)
        rejected(lambda:check(bytes(data)),stem);controls[label]=hex(pc)
    probe=c.Audit();x=probe.variable("public");probe.equation([x,x],x,False)
    rejected(lambda:c.verify([probe],z3,work),"reachable byte equality certificate failed")
    controls["keep a canceled symbolic byte"]="SMT satisfiable"
    return controls


def replay(args,work):
    root=args.source.resolve();require(sha(root/PARENT)==PIN,"different measured post-reseed parent")
    parent=json.loads((root/PARENT).read_bytes())
    require(sha(args.elf)==parent["client_sha256"]==CLIENT,"different pinned client")
    sys.path[1:1]=[str(root/"proof"/n) for n in ("client-p384-signature-input","client-p384-field-add",
                        "client-cose-signature","nsm-issuer","client-p384")]
    import capstone,triton,machine_aes,provider,archived,certificate
    from dispatch import integration
    import fixtures
    raw=args.elf.read_bytes()
    tools={n:getattr(args,n) for n in ("z3","clang","lld","qemu")}
    tools["capstone"]=Path(capstone._cs._name);tools["triton"]=Path(inspect.getfile(triton))
    for p in tools["triton"].with_name("triton_library.libs").iterdir():
        if p.is_file():tools[p.name]=p
    pins={n:sha(p) for n,p in tools.items()}
    require(all(parent["tools_sha256"].get(n)==v for n,v in pins.items()),"changed selected toolchain")
    syms,_=integration.native.elf.machine.symbols(raw);linked={}
    for name,addr in (("aes_v8_set_encrypt_key",0x3f09a0),("aes_v8_ecb_encrypt",0x3f0d00),
            ("EVP_CipherUpdate",0x403850),("EVP_EncryptUpdate",0x403860),("ossl_cipher_generic_block_update",0x50dc44),
            ("ossl_cipher_hw_generic_ecb",0x511848),("ossl_prov_cipher_hw_aes_ecb",0x490578),
            ("cipher_hw_aes_arm_initkey",0x4905f0),("cipher_hw_aes_initkey",0x490664)):
        [r]=[r for r in syms if r["symbol"]==name and r["address"]==addr]
        n=r["size"];linked[name]=dict(pc=hex(addr),bytes=n,sha256=hashlib.sha256(integration.native.elf._linked_data(raw,addr,n,5)).hexdigest())
    require(linked["EVP_CipherUpdate"]==parent["linked"]["EVP_CipherUpdate"],"different original EVP")
    audits=[certificate.Audit() for _ in range(5)]
    keys=machine_aes.expand(raw,audits[0]);blocks={};updates={}
    for i,(n,alias) in enumerate([(16,False),(16,True),(48,False),(48,True)],1):
        path=f"{n}/"+("in-place" if alias else "disjoint")
        blocks[path]=machine_aes.blocks(raw,n,alias,audits[i]);updates[path]=provider.update(raw,n,alias)
    installs={f"{name}/{int(fast)}":provider.install(raw,mode,fast)
              for mode,name in ((1,"ECB"),(5,"CTR")) for fast in (False,True)}
    select={name:provider.selected_table(raw,flag) for flag,name in ((False,"other"),(True,"ARM AES"))}
    arithmetic=certificate.verify(audits,args.z3,work)
    kat=fixtures.run(args,work,HERE,linked,CLIENT);traces=archived.run(args,root,work,CLIENT)
    for cpu,rows in traces.items():
        require([v["input_sha256"] for v in rows]==[v["input_sha256"] for v in parent["archived"][cpu]],
                "different source archive "+cpu)
    neg=mutations(raw,args.z3,work)
    inputs={}
    for module in tuple(sys.modules.values()):
        name=getattr(module,"__file__","")
        if name and name.endswith(".py"):
            p=Path(name).resolve()
            if p.is_relative_to(root):inputs[str(p.relative_to(root))]=sha(p)
    for name in ("proof/client-p384-blinding-reserve/observations.py","proof/client-p384/fixture.S",
                 "proof/client-p384/vectors.py","experiments/arm64-client/profiles.json","tee/nitro/aws-root.der",
                 "tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin"):
        inputs[name]=sha(root/name)
    for name in ("README.md","check.py","machine_aes.py","provider.py","certificate.py","fips.py","fixtures.py","archived.py","kat.S"):
        inputs[str(LEAF/name)]=sha(HERE/name)
    return dict(schema="selected-reseed-arm-aes256-v1",parents_sha256={PARENT:PIN},inputs_sha256=inputs,
                tools_sha256=pins,client_sha256=CLIENT,source_revision=parent["source_revision"],linked=linked,
                schedule=keys,block_cases=blocks,provider_updates=updates,provider_installs=installs,feature_tables=select,
                byte_certificate=arithmetic,native_archives=traces,native_known_answers=kat,semantic_controls=neg,
                result=dict(standard="FIPS 197 AES-256",key_bytes=32,round_keys=15,schedule_bytes_with_round_count=244,
                            provider_schedule_offset=192,blocks_per_update=[1,3],admitted_alias=["exact in-place","disjoint"],
                            archive_reseed_update_lengths=[48]*5+[16]*3,archive_key_installs=3),
                scope=dict(arm_aes_capability=True,valid_returning_usable_EVP_and_mode_state=True,
                           raw_install_entry="cipher_hw_aes_arm_initkey",full_EVP_init_above_hardware_callback=False,
                           requires_state_and_schedule_lifetime_between_calls=True,ecb_block_encryption=True,
                           ctr_mode_keystream_encryption=False,software_fallback_algorithm=False,ideal_cipher_replacement=False,
                           production_entropy=False,operator_release=False))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("elf","qemu","clang","lld","z3"):parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--source",type=Path,default=HERE.parents[1]);parser.add_argument("--work",type=Path)
    mode=parser.add_mutually_exclusive_group(required=True);mode.add_argument("--check",type=Path);mode.add_argument("--output",type=Path)
    args=parser.parse_args()
    with TemporaryDirectory(dir=args.work,prefix="aes-physical-") as d:result=replay(args,Path(d))
    data=(json.dumps(result,sort_keys=True,indent=2)+"\n").encode()
    if args.output:args.output.write_bytes(data)
    else:require(args.check.read_bytes()==data,"different measured AES receipt")
    print(f"{result['byte_certificate']['universal_shapes']} SMT byte-equivalence shapes, "
          f"{len(result['semantic_controls'])} rejected mutations, {sum(map(len,result['native_archives'].values()))} archived runs")
