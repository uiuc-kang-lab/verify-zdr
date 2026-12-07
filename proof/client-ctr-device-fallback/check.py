#!/usr/bin/env python3
"""Verify the selected OpenSSL fallback after an incomplete primary 48-byte seed read."""
import argparse
from functools import lru_cache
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
LEAF="proof/client-ctr-device-fallback/"
PARENT="proof/client-ctr-primary-source/evidence.json"
PIN="1e5b5765a0b6880acc332eaf1764947eaf5d1dc71dd3f1b637bfe9f27b164c78"
CLIENT="4c47049940e2a349be7ec0c8b257f57634ca5581bfa52004e3d5a0114b775c38"

def require(ok,message):
    if not ok:raise ValueError(message)

def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

def strict(verus,work):
    path=work/"accounting.rs"
    source=(HERE/path.name).read_text()
    def check(content,extra):
        path.write_text(content)
        c=subprocess.run([verus,"--crate-type","lib","--num-threads","1","--triggers-mode","silent",
                          "--out-dir",work,*extra,path],cwd=work,capture_output=True,text=True,timeout=200)
        log=c.stdout+c.stderr;m=re.search(r"verification results:: (\d+) verified, (\d+) errors?",log)
        require(m,"missing Verus diagnosis: "+log[-1000:])
        return c.returncode,int(m[1]),int(m[2]),log
    c,n,e,log=check(source,["--no-cheating"])
    require(c==e==0 and n>=10 and "partial verification" not in log,"incomplete full mathematical proof")
    out={}
    for label,old,new,fn in (
        ("remove one read from total cap","calls(h)<=156","calls(h)<=155","combined"),
        ("ignore successful device returns","t.used_device_path && t.published.is_some()","t.used_device_path && t.published.is_none()","fallback_charge")):
        require(source.count(old)==1,"ambiguous control")
        code,_,e,log=check(source.replace(old,new),["--verify-root","--verify-function","*"+fn])
        require(code and e and "postcondition not satisfied" in log and "accounting.rs:" in log and
                "resource limit" not in log and "timed out" not in log,"unexpected control result: "+log[-700:])
        out[label]="rejected postcondition"
    return dict(obligations=n,mutations=out)

def maximum():
    # Independent finite dynamic program over all valid positive widths and lost attempts.
    @lru_cache(maxsize=None)
    def remaining(lane,filled,chances):
        if filled==48 or lane==5:return 0
        positives=[remaining(lane,filled+n,3) for n in range(1,49-filled)]
        retry=remaining(lane+1,filled,3) if chances==1 else remaining(lane,filled,chances-1)
        return 1+max(*positives,retry,remaining(lane+1,filled,3))
    value=remaining(0,0,3)
    require(value==156,"unexpected finite maximum")
    return dict(maximum_data_returns=value,states=remaining.cache_info().currsize)

def replay(a,root,work):
    require(sha(root/PARENT)==PIN and sha(a.elf)==CLIENT,"changed predecessor or ELF")
    parent=json.loads((root/PARENT).read_bytes())
    require(parent["client_sha256"]==CLIENT and parent["result"]["linux_syscall"]==278 and
            parent["result"]["maximum_direct_returning_calls"]==144 and parent["scope"]["direct_fallback_handoff_checked"]
            and not parent["scope"]["device_fallback_data_law"],"wrong direct caller or scope")
    sys.path[1:1]=[str(root/"proof"/n) for n in ("client-ctr-primary-source","client-ctr-instantiate",
          "client-p384-signature-input","client-p384-field-add","client-cose-signature","nsm-issuer","client-p384")]
    import capstone,triton
    import gates,devices,issue,controls
    from dispatch import integration
    tools={"verus":a.verus,"z3":a.verus.parent/"z3","rust_verify":a.verus.parent/"rust_verify","vstd.vir":a.verus.parent/"vstd.vir",
           "capstone":Path(capstone._cs._name),"triton":Path(inspect.getfile(triton))}
    for p in tools["triton"].with_name("triton_library.libs").iterdir():
        if p.is_file():tools[p.name]=p
    tp={n:sha(p) for n,p in tools.items()}
    require(all(parent["tools_sha256"].get(n)==v for n,v in tp.items()),"changed selected proof tools")
    raw=a.elf.read_bytes();syms,_=integration.native.elf.machine.symbols(raw)
    linked={}
    for n in ("ossl_pool_acquire_entropy","seed_get_seed","ossl_rand_pool_init","ossl_rand_pool_add_begin","ossl_rand_pool_add_end",
              "ossl_rand_pool_bytes_needed","ossl_rand_pool_entropy_available","ossl_rand_pool_adin_mix_in","ossl_rand_pool_free",
              "read","__syscall_cp","__syscall_ret","select","shmget","shmat","uname","atoi","strchr","fstat","open"):
        [z]=[v for v in syms if v["symbol"]==n]
        addr,size=z["address"],z["size"]
        linked[n]=dict(pc=hex(addr),bytes=size,sha256=hashlib.sha256(integration.native.elf._linked_data(raw,addr,size,5)).hexdigest())
        if n in parent["linked"]:require(linked[n]==parent["linked"][n],"changed predecessor function "+n)
    init=gates.initial_cache(raw)
    versions={c+"/"+str(int(dot)):gates.version(raw,c,dot) for c in ("old","four early","four late","new") for dot in (False,True)}
    readiness={c:gates.ready(raw,c) for c in ("already ready","marker attached","marker attachment refused","no uname",
                    "open refused","read one","read zero","read interrupt")}
    waitset={str(k)+"/"+str(int(retry)):gates.small_fd(raw,k,retry) for k in range(16) for retry in (False,True)}
    qualification={str(int(b)):gates.qualify(raw,b) for b in (False,True)}
    contacts={str(j)+"/"+c:devices.select(raw,j,c) for j in range(4) for c in (*devices.COMPARE,"match","old stat failure","new ready","new open failure","new stat failure")}
    pool_cuts={hex(pc)+"/"+str(int(b)):devices.pool_cut(raw,pc,b) for pc in (gates.ADMITTED,gates.BLOCKED,0x4f8198) for b in (False,True)}
    transitions={c:devices.step(raw,c) for c in devices.CASES}
    progress={str(j)+"/"+str(int(b)):devices.next_device(raw,j,b) for j in range(4) for b in (False,True)}
    handoff={c:issue.joined(raw,c) for c in issue.CASES}
    law=strict(a.verus,work);mut=controls.native(raw)
    inputs={}
    for m in tuple(sys.modules.values()):
        n=getattr(m,"__file__","")
        if n and n.endswith(".py"):
            p=Path(n).resolve()
            if p.is_relative_to(root):inputs[str(p.relative_to(root))]=sha(p)
    for n in ("README.md","check.py","gates.py","devices.py","issue.py","controls.py","accounting.rs"):
        inputs[LEAF+n]=sha(HERE/n)
    for n in ("experiments/arm64-client/profiles.json","assurance/security-experiment.md"):inputs[n]=sha(root/n)
    return dict(schema="selected-primary-device-fallback-v1",client_sha256=CLIENT,source_revision=parent["source_revision"],
        parents_sha256={PARENT:PIN},inputs_sha256=inputs,tools_sha256=tp,linked=linked,cache=init,versions=versions,
        readiness=readiness,low_fd_readiness=waitset,readiness_results=qualification,device_admission=contacts,
        device_steps=transitions,pool_cuts=pool_cuts,device_indices=progress,joined_handoffs=handoff,strict_verus=law,
        finite_counts=maximum(),semantic_controls=mut,
        result=dict(modern_cold_declines_devices_from_linux=[4,8],positive_direct_prefix_retained=True,
            existing_marker_lookup_suffices_even_if_attach_fails=True,device_paths=list(gates.PATHS),
            direct_data_returns_max=144,total_data_returns_max=156,old_readiness_retry_limit=None,
            credited_bits_per_returned_octet=8,successful_primary_bytes=48,
            returned_seed_total_variation_if_devices_suppressed="weight of successful device recoveries divided by total returning weight"),
        scope=dict(OS_call_prefix_writes_AND_correct_resource_semantics=True,standard_release_string_parsing=True,
            selected_static_client_and_ordinary_live_storage=True,positive_pool_size_and_no_concurrent_metadata_race=True,
            calling_thread_cancellation_point_may_not_return=True,readiness_syscalls_in_156=False,
            closed_form_for_elapsed_time_or_all_syscalls=False,host_kernel_version_or_device_identity_measured=False,
            deployment_fallback_frequency=None,device_entropy_law=False,operator_release=False))

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    for n in ("elf","verus"):parser.add_argument("--"+n,type=Path,required=True)
    parser.add_argument("--source",type=Path,default=HERE.parents[1]);parser.add_argument("--work",type=Path)
    mode=parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--check",type=Path);mode.add_argument("--output",type=Path)
    a=parser.parse_args()
    with TemporaryDirectory(dir=a.work,prefix="device-fallback-") as d:r=replay(a,a.source.resolve(),Path(d))
    data=(json.dumps(r,indent=2,sort_keys=True)+"\n").encode()
    if a.output:a.output.write_bytes(data)
    else:require(a.check.read_bytes()==data,"changed fallback proof evidence")
    print(f"Verified {r['strict_verus']['obligations']} formal obligations, {len(r['device_admission'])} device admission cases, "
          f"{len(r['joined_handoffs'])} original publication paths and {len(r['semantic_controls'])+len(r['strict_verus']['mutations'])} rejected controls")

if __name__=="__main__":main()
