#!/usr/bin/env python3
"""Replay the returned first-parent seed and child-input support of the pinned ARM64 client."""
import argparse
import hashlib
import importlib.util
import inspect
import json
from pathlib import Path
import sys
from tempfile import TemporaryDirectory

sys.dont_write_bytecode=True
HERE=Path(__file__).resolve().parent
LEAF="proof/client-ctr-parent-seed/"
CLIENT="4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"
PINS={"client-ctr-instantiate":"ea8220ad9515dd64a70a1a097d6a227985d1c08cf09304198ce7160d1e519b61",
      "client-reseed-scalar-continuity":"fab7a3ddd993b168c371a02ecdfc5fa101ba5e12664f3186258133791f53997a",
      "client-drbg-ctr-stream":"3852c0396362cda1257348cd00fef86a32132421329a25bfe94f7bcd109541b3",
      "client-reseed-aes-physical":"c4c5d1ee42844cf84e6f7a8bf0bdc8f5be6632e7785d945f86f55d1db54f59dd",
      "client-ctr-reseed-transition":"a6ff86efa8b18bc21a578ca955dafd8818f8baf73d37a9557e25012c67d11bd0",
      "client-ctr-block-state":"f13c60c0106fb8b769027792d3a9036c007d3f2640417e959ac3a96eaf96bc9a"}


def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()


def require(ok,msg):
    if not ok:raise ValueError(msg)


def load(name,p):
    spec=importlib.util.spec_from_file_location(name,p);m=importlib.util.module_from_spec(spec);spec.loader.exec_module(m)
    return m


def replay(args,root,work):
    parents={};parent_pins={}
    for name,pin in PINS.items():
        p="proof/"+name+"/evidence.json";require(sha(root/p)==pin,"changed predecessor "+name)
        parents[name]=json.loads((root/p).read_bytes());parent_pins[p]=pin
    initial=parents["client-ctr-instantiate"];continuity=parents["client-reseed-scalar-continuity"]
    require(sha(args.elf)==CLIENT and all(r["client_sha256"]==CLIENT and r["source_revision"]==initial["source_revision"]
                for r in parents.values()),"changed client or source")
    dirs=("client-ctr-instantiate","client-reseed-aes-physical","client-drbg-ctr-stream","client-ctr-block-state",
          "client-reseed-scalar-continuity","client-ctr-reseed-transition","client-p384-signature-input","client-p384-field-add",
          "client-cose-signature","nsm-issuer","client-p384")
    sys.path[1:1]=[str(root/"proof"/n) for n in dirs]
    import capstone,triton
    from cryptography.hazmat.bindings import _rust
    from dispatch import integration
    import parent_draw,issuance,controls,public_parent,archived_parent,permutation,strict
    physical=load("physical_fips_fixtures",root/"proof/client-reseed-aes-physical/fixtures.py")
    tools={n:getattr(args,n) for n in ("qemu","clang","lld","verus")};tools.update({n:args.verus.parent/n for n in ("z3","vstd.vir","rust_verify")})
    tools["capstone"]=Path(capstone._cs._name);tools["triton"]=Path(inspect.getfile(triton))
    tools["public_AES_reference_cryptography"]=Path(_rust.__file__)
    for p in tools["triton"].with_name("triton_library.libs").iterdir():
        if p.is_file():tools[p.name]=p
    toolpins={k:sha(p) for k,p in tools.items()}
    require(all(any(r["tools_sha256"].get(n)==v for r in parents.values()) for n,v in toolpins.items()),"changed proof tool")
    raw=args.elf.read_bytes();syms,_=integration.native.elf.machine.symbols(raw);linked={}
    for name in ("__libc_start_main","EVP_CIPHER_CTX_new","EVP_aes_256_ecb","EVP_aes_256_ctr","EVP_CipherInit_ex",
                 "drbg_ctr_instantiate","drbg_ctr_generate","ossl_drbg_get_seed","openssl_get_fork_id","ossl_prov_drbg_generate",
                 "ctr_update","ctr_BCC_update","aes_v8_set_encrypt_key","aes_v8_ecb_encrypt","OPENSSL_cleanse",
                 "ossl_prov_drbg_instantiate","CRYPTO_secure_clear_free"):
        [z]=[r for r in syms if r["symbol"]==name];pc,n=z["address"],z["size"]
        linked[name]=dict(symbol=name,pc=hex(pc),bytes=n,sha256=hashlib.sha256(integration.native.elf._linked_data(raw,pc,n,5)).hexdigest(),
                          aliases=[s["symbol"] for s in syms if s["address"]==pc and s["symbol"]!=name])
    positive={c:parent_draw.run(raw,c) for c in parent_draw.CLASSES}
    failures={f:parent_draw.run(raw,"one then two",f) for f in positive["one then two"]["calls"]}
    issuing={k+"/"+str(int(l)):issuance.run(raw,k,l) for k in issuance.CASES for l in (False,True) if l or k!="lock failure"}
    inverse=permutation.prove(physical.Numeric);require(inverse==continuity["left_inverse"],"different physical AES inverse")
    proof=strict.run(args.verus,root,HERE,work);vectors=public_parent.run(args,root,HERE,work,linked,CLIENT)
    archives=archived_parent.run(args,root,work,CLIENT)
    require(all([r["input_sha256"] for r in archives[k]]==[r["input_sha256"] for r in initial["archived"][k]]
                for k in ("cortex-a53","max")),"different historical cryptographic inputs")
    changes=controls.native(raw)
    inputs={}
    for mod in tuple(sys.modules.values()):
        n=getattr(mod,"__file__","")
        if n and n.endswith(".py"):
            p=Path(n).resolve()
            if p.is_relative_to(root):inputs[str(p.relative_to(root))]=sha(p)
    for n in ("proof/client-reseed-aes-physical/fixtures.py","proof/client-p384-blinding-reserve/observations.py",
              "proof/client-p384/vectors.py","proof/client-p384/fixture.S","proof/client-p384-native-blinding/history.rs",
              "proof/client-p384-retained-draw/law.rs","proof/client-ctr-block-state/support.rs","proof/client-reseed-scalar-continuity/scalar.rs",
              "tee/nitro/aws-root.der","tee/nitro/tests/fixtures/aws-attestation/att_doc_sample.bin","experiments/arm64-client/profiles.json"):
        inputs[n]=sha(root/n)
    for n in ("check.py","README.md","parent_draw.py","issuance.py","archived_parent.py","public_parent.py","public.S",
              "controls.py","population.rs","strict.py"):inputs[LEAF+n]=sha(HERE/n)
    b=1<<128
    return dict(schema="selected-native-ctr-parent-seed-v1",source_revision=initial["source_revision"],client_sha256=CLIENT,
                parents_sha256=parent_pins,tools_sha256=toolpins,inputs_sha256=inputs,linked=linked,
                parent_updates=positive,failed_provider_prefixes=failures,issuance=issuing,
                physical_inverse=inverse,strict_verus=proof,public_vectors=vectors,archived=archives,native_controls=changes,
                result=dict(parent_request_bits=384,parent_generate_strength=256,issued_seed_bytes=48,
                            additional_input="own parent address as eight little-endian bytes",DF_input_bytes=8,DF_padded_bytes=32,
                            BCC_three_lane_batches=3,reused_DF_bytes_at_successor=48,
                            output_counters=[1,2,3],successor_counters=[4,5,6],parent_AES_blocks_without_reseed=21,
                            exact_seed_support_upper_bound=b*(b-1)*(b-2),unsupported_uniform_tickets=b*(3*b-2),
                            uniform_seed_event_gap_numerator=3*b-2,uniform_seed_event_gap_denominator=b*b,
                            child_seed_allocation_is_parent_output=True),
                scope=dict(checked_additional_input_path="ready AES-256/DF parent, guard does not trigger reseed",
                           default_method_tables_and_matching_live_keys=True,successful_ordinary_allocation_and_lock=True,
                           ready_parent_and_reported_clock_pid_upstream_epoch=True,
                           due_reseed_handoff_and_failure_cleanup=True,due_reseed_internals_with_address_derived=False,
                           upstream_OS_seed_origin=False,entropy_distribution=False,uniform_distinct_seed_law=False,
                           internal_test_applies_to_public_transcript=False,operator_release=False))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    for k in ("elf","qemu","clang","lld","verus"):parser.add_argument("--"+k,type=Path,required=True)
    parser.add_argument("--source",type=Path,default=HERE.parents[1]);parser.add_argument("--work",type=Path)
    group=parser.add_mutually_exclusive_group(required=True);group.add_argument("--check",type=Path);group.add_argument("--output",type=Path)
    a=parser.parse_args()
    with TemporaryDirectory(dir=a.work,prefix="parent-seed-") as d:r=replay(a,a.source.resolve(),Path(d))
    encoded=(json.dumps(r,sort_keys=True,indent=2)+"\n").encode()
    if a.output:a.output.write_bytes(encoded)
    else:require(a.check.read_bytes()==encoded,"different initial-parent seed receipt")
    print(f"{r['strict_verus']['obligations']} strict obligations, {len(r['failed_provider_prefixes'])} failed native prefixes, "
          f"{len(r['native_controls'])+len(r['strict_verus']['controls'])} rejected mutations, 12 original and 8 public executions")
