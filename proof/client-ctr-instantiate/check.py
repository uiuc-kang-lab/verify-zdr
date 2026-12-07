#!/usr/bin/env python3
"""Replay the measured AES-256 CTR child instantiation and its initial state handoff."""
import argparse
import hashlib
import inspect
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
LEAF="proof/client-ctr-instantiate/"
CLIENT="4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
PINS={
    "client-reseed-scalar-continuity":"fab7a3ddd993b168c371a02ecdfc5fa101ba5e12664f3186258133791f53997a",
    "client-drbg-ctr-stream":"3852c0396362cda1257348cd00fef86a32132421329a25bfe94f7bcd109541b3",
    "client-reseed-aes-physical":"c4c5d1ee42844cf84e6f7a8bf0bdc8f5be6632e7785d945f86f55d1db54f59dd",
    "client-ctr-reseed-transition":"a6ff86efa8b18bc21a578ca955dafd8818f8baf73d37a9557e25012c67d11bd0"}


def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()


def require(ok,msg):
    if not ok:raise ValueError(msg)


def replay(args,root,work):
    parents={};parent_pins={}
    for name,pin in PINS.items():
        path="proof/"+name+"/evidence.json";require(sha(root/path)==pin,"different predecessor "+name)
        parents[name]=json.loads((root/path).read_bytes());parent_pins[path]=pin
    stream=parents["client-drbg-ctr-stream"]
    require(sha(args.elf)==CLIENT and all(v["client_sha256"]==CLIENT and v["source_revision"]==stream["source_revision"]
                for v in parents.values()),"different selected ARM64 trusted client or source")
    dirs=("client-reseed-aes-physical","client-drbg-ctr-stream","client-ctr-reseed-transition","client-p384-signature-input",
          "client-p384-field-add","client-cose-signature","nsm-issuer","client-p384")
    sys.path[1:1]=[str(root/"proof"/n) for n in dirs]
    import capstone,triton
    from dispatch import integration
    import allocation,instance,setup_path,cold_key,public_vectors,archived_init,negatives
    from cryptography.hazmat.bindings import _rust
    tools={name:getattr(args,name) for name in ("qemu","clang","lld")}
    tools["capstone"]=Path(capstone._cs._name);tools["triton"]=Path(inspect.getfile(triton))
    for p in tools["triton"].with_name("triton_library.libs").iterdir():
        if p.is_file():tools[p.name]=p
    pins={k:sha(v) for k,v in tools.items()}
    require(all(any(v["tools_sha256"].get(n)==x for v in parents.values()) for n,x in pins.items()),"changed toolchain")
    pins["public_AES_reference_cryptography"]=sha(Path(_rust.__file__))
    raw=args.elf.read_bytes();syms,_=integration.native.elf.machine.symbols(raw)
    linked={}
    for name in ("__libc_start_main","EVP_CIPHER_CTX_new","EVP_aes_256_ecb","EVP_aes_256_ctr",
                 "EVP_CipherInit_ex","EVP_CipherUpdate","EVP_CIPHER_CTX_get_key_length","ossl_cipher_generic_get_ctx_params",
                 "aes_v8_set_encrypt_key","aes_v8_ecb_encrypt","ossl_prov_drbg_instantiate","drbg_ctr_new_wrapper",
                 "drbg_ctr_new","drbg_ctr_set_ctx_params_locked","drbg_ctr_instantiate","ctr_update","ctr_BCC_update",
                 "drbg_ctr_generate","drbg_ctr_reseed","get_entropy","ossl_prov_drbg_generate","CRYPTO_zalloc",
                 "CRYPTO_secure_zalloc","OPENSSL_cleanse","memset"):
        [item]=[s for s in syms if s["symbol"]==name];pc,n=item["address"],item["size"]
        linked[name]=dict(symbol=name,pc=hex(pc),bytes=n,sha256=hashlib.sha256(integration.native.elf._linked_data(raw,pc,n,5)).hexdigest(),
                          aliases=[s["symbol"] for s in syms if s["address"]==pc and s["symbol"]!=name])
    allocs={f"{n}/{r}/{int(z)}/{int(c)}":allocation.run(raw,n,r,z,c) for n in (176,192,288)
            for r in (0,16,32,48) for z in (False,True) for c in (False,True)}
    slots=setup_path.constructor(raw);new=setup_path.allocate_state(raw)
    cfg={str(mask):setup_path.configure(raw,mask) for mask in range(8)}
    common={k:setup_path.common(raw,k=="algorithm error") for k in ("success","algorithm error")}
    cold={str(m):cold_key.run(raw,m) for m in (1,5)}
    default=instance.run(raw);dynamic=instance.run(raw,False)
    failed={label:instance.run(raw,True,label) for label in ("null entropy",*default["calls"])}
    public=public_vectors.check(args,root,HERE,work,linked,CLIENT)
    archived=archived_init.run(args,root,work,CLIENT)
    require(all([r["input_sha256"] for r in archived[k]]==[r["input_sha256"] for r in stream["native_archives"][k]]
            for k in ("max","cortex-a53")),"different real signature fixtures")
    controls=negatives.controls(raw)
    inputs={}
    for mod in tuple(sys.modules.values()):
        name=getattr(mod,"__file__","")
        if name and name.endswith(".py"):
            p=Path(name).resolve()
            if p.is_relative_to(root):inputs[str(p.relative_to(root))]=sha(p)
    for name in ("proof/client-p384-blinding-reserve/observations.py","proof/client-p384/vectors.py","proof/client-p384/fixture.S",
                "tee/nitro/aws-root.der","tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin","experiments/arm64-client/profiles.json"):
        inputs[name]=sha(root/name)
    for name in ("README.md","allocation.py","archived_init.py","check.py","cold_key.py","instance.py","negatives.py",
                 "public.S","public_vectors.py","setup_path.py"):inputs[LEAF+name]=sha(HERE/name)
    return dict(schema="selected-native-ctr-instantiation-v1",client_sha256=CLIENT,source_revision=stream["source_revision"],
                parents_sha256=parent_pins,inputs_sha256=inputs,tools_sha256=pins,linked=linked,allocations=allocs,
                constructor=slots,state_allocation=new,configurations=cfg,common_instantiate=common,first_key_install=cold,
                linked_personalization=default,symbolic_personalization=dynamic,reported_failures=failed,
                public_known_states=public,archived=archived,semantic_controls=controls,
                result=dict(alg_state_bytes=176,new_EVP_context_bytes=192,common_child_bytes=288,parent_seed_bytes=48,
                    combined_request_bits=384,parent_generation_strength=256,explicit_nonce_bytes=0,
                    personalization_bytes=29,default_personalization=instance.DEFAULT.hex(),fixed_BCC_key=bytes(range(32)).hex(),
                    DF_input_bits=616,DF_input_bytes=77,DF_length_field_units="bytes",DF_padded_bytes=96,
                    BCC_three_lane_batches=7,zero_key_counter_blocks=[1,2,3],expansion_blocks=3,physical_AES_blocks=27,
                    initial_key_bytes=32,initial_V_bytes=16,successful_common_state=1,initial_generate_count=1,
                    cleansed_initial_seed_bytes=48,original_archive_subsequent_reseed_bytes=32),
                scope=dict(numeric_sources_and_tables="pinned AES-capable ARM64 client",symbolic_seed_and_personalization=True,
                    ordinary_fresh_nonoverlapping_16_aligned_malloc=True,correct_live_provider_fetch_and_generic_method_initialization=True,
                    selected_ready_EVP_storage_and_dispatch_tables=True,successful_parent_generate_and_strength_query=True,
                    returning_clock_and_ordinary_free=True,prediction_resistance=False,arbitrary_seed_lengths=False,
                    entropy_distribution=False,ideal_cipher_or_AES_security_bound=False,consumer_first_draw_without_intervening_reseed=False,
                    unbounded_context_lifetime=False,operator_release=False))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for name in ("elf","qemu","clang","lld"):parser.add_argument("--"+name,type=Path,required=True)
    parser.add_argument("--source",type=Path,default=HERE.parents[1]);parser.add_argument("--work",type=Path)
    outputs=parser.add_mutually_exclusive_group(required=True)
    outputs.add_argument("--check",type=Path);outputs.add_argument("--output",type=Path)
    args=parser.parse_args()
    with TemporaryDirectory(dir=args.work,prefix="ctr-initialize-") as d:receipt=replay(args,args.source.resolve(),Path(d))
    encoded=(json.dumps(receipt,indent=2,sort_keys=True)+"\n").encode()
    if args.output:args.output.write_bytes(encoded)
    else:require(args.check.read_bytes()==encoded,"different native instantiation receipt")
    print(f"{len(receipt['allocations'])} allocator classes, {len(receipt['reported_failures'])} stopped paths, "
          f"{sum(map(len,receipt['archived'].values()))} archived signature calls, {len(receipt['semantic_controls'])} rejected controls")
