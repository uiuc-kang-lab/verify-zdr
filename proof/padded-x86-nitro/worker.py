"""Check the one-use worker path in the service measured in the development run."""
import argparse
import hashlib
import json
from pathlib import Path
import re
import struct
import subprocess

from capstone import Cs, CS_ARCH_X86, CS_MODE_64, CS_GRP_JUMP, CS_GRP_RET
from capstone.x86 import X86_OP_IMM, X86_OP_MEM, X86_REG_RIP

HERE=Path(__file__).resolve().parent


def check(service):
    raw=service.read_bytes()
    pin=json.loads((HERE/"image-evidence.json").read_bytes())["customer_files"]["rootfs/service"]
    if pin!={"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest()}:
        raise ValueError("different x86 service")
    symbols={}
    for row in subprocess.check_output(["nm","-nSC",service],text=True).splitlines():
        fields=row.split(maxsplit=3)
        if len(fields)==4 and fields[2] in ("t","T","W"):
            symbols[fields[3]]=(int(fields[0],16),int(fields[1],16))
    def one(part):
        [value]=[v for k,v in symbols.items() if part in k]
        return value
    relocs={int(m[1],16):int(m[2],16) for m in re.finditer(
        r"^([0-9a-f]+)\s+[0-9a-f]+\s+R_X86_64_RELATIVE\s+([0-9a-f]+)$",
        subprocess.check_output(["readelf","-rW",service],text=True),re.M)}
    def target(i):
        operand=i.operands[0]
        if operand.type==X86_OP_IMM:
            return operand.imm
        if operand.type==X86_OP_MEM and operand.mem.base==X86_REG_RIP and not operand.mem.index:
            return relocs.get(i.address+i.size+operand.mem.disp)
    def function(part):
        base,length=symbols[part] if part in symbols else one(part)
        start=struct.unpack_from("<Q",raw,32)[0]
        stride,n=struct.unpack_from("<HH",raw,54)
        segments=[struct.unpack_from("<II6Q",raw,start+j*stride) for j in range(n)]
        [data]=[raw[off+base-v:off+base-v+length] for typ,flags,off,v,_,size,_,_ in segments
                if typ==1 and flags==5 and v<=base<=v+size-length]
        cs=Cs(CS_ARCH_X86,CS_MODE_64)
        cs.detail=True
        code={i.address:i for i in cs.disasm(data,base)}
        if sum(i.size for i in code.values())!=length:
            raise ValueError("incomplete disassembly "+part)
        noreturn={v[0] for k,v in symbols.items() if k in {
            "core::slice::index::slice_index_fail","alloc::alloc::handle_alloc_error",
            "core::panicking::panic_bounds_check","core::panicking::panic_fmt","std::process::exit","alloc::raw_vec::handle_error"}}
        # The pinned start routine dispatches five error variants through a
        # read-only signed-offset table after checking the unsigned byte index.
        switch_pc=0x1b247
        switch_entry=0x1b22e
        switch_targets=[]
        if switch_pc in code:
            guard=bytes.fromhex("3c04 0f8735ffffff 0fb6c0 488d0dfcfe0900 48630481 4801c8 ffe0")
            if data[switch_entry-base:switch_pc+2-base]!=guard:
                raise ValueError("different jump-table guard")
            table=0xbb13c
            [offset]=[off+table-v for typ,flags,off,v,_,size,_,_ in segments
                      if typ==1 and not flags&2 and v<=table<=v+size-20]
            switch_targets=[table+d for d in struct.unpack_from("<5i",raw,offset)]
        edges={}
        calls={}
        for pc,i in code.items():
            after=pc+i.size
            if i.group(CS_GRP_RET) or i.mnemonic in ("ud2","hlt"):
                dest=[]
            elif pc==switch_pc:
                dest=switch_targets
            elif i.group(CS_GRP_JUMP):
                addr=target(i)
                if addr is None:
                    raise ValueError("unresolved jump")
                if addr not in code and i.mnemonic!="jmp":
                    raise ValueError("external conditional branch")
                dest=([addr] if addr in code else [])+([] if i.mnemonic=="jmp" else [after])
            else:
                dest=[after]
                if i.mnemonic=="call":
                    calls[pc]=target(i)
                    if calls[pc] in noreturn:
                        dest=[]
            if any(d not in code for d in dest):
                raise ValueError("invalid successor")
            if switch_targets and any(switch_entry<d<=switch_pc and (d!=after or pc<switch_entry) for d in dest):
                raise ValueError("jump into guarded dispatch")
            edges[pc]=dest
        def reachable(initial,skip=None):
            seen=set()
            pending=list(initial)
            while pending:
                pc=pending.pop()
                if pc!=skip and pc not in seen:
                    seen.add(pc)
                    pending.extend(edges[pc])
            return seen
        def once(name,prior=None,occurrence=None):
            dest=one(name)[0] if name not in symbols else symbols[name][0]
            sites=sorted(pc for pc,t in calls.items() if t==dest and pc in reachable([base]))
            if occurrence is None:
                [site]=sites
            else:
                index, count=occurrence
                if len(sites)!=count:
                    raise ValueError(f"unexpected number of {name} call sites")
                site=sites[index]
            if site in reachable(edges[site]):
                raise ValueError(f"repeatable {name}")
            if prior is not None and site in reachable([base],prior):
                raise ValueError(f"bypass before {name}")
            return site
        return code,reachable,once
    lifecycle="lifecycle::execute::<nitro_service::LinuxPlatform>"
    _,_,once=function("nitro_service::main")
    dispatch=once(lifecycle)
    lc, reach, once=function(lifecycle)
    fork=once("fork")
    session_part="as confined_boundary::lifecycle::Platform>::session"
    worker=once(session_part,fork)
    test=lc[fork+lc[fork].size]
    branch=lc[test.address+test.size]
    if (test.mnemonic,test.op_str,branch.mnemonic)!=("test","eax, eax","je"):
        raise ValueError("different fork-result split")
    if worker not in reach([target(branch)]) or worker in reach([branch.address+branch.size]):
        raise ValueError("session outside child edge")
    _,_,once=function(session_part)
    bind=once("<vsock::VsockListener>::bind_with_cid_port")
    accept=once("<vsock::VsockListener>::accept",bind)
    serving="confined_nitro::protocol::serve_model::<"
    handle=once(serving,accept)
    _,_,once=function(serving)
    read="confined_boundary::effects::read_frame::<"
    write="confined_boundary::effects::write_frame::<"
    nonce=once(read,occurrence=(0,2))
    start=once("confined_boundary::server::start::<",nonce)
    encode=once("confined_boundary::offer::encode",start)
    offer=once(write,encode,(0,2))
    first=once(read,offer,(1,2))
    finish=once(">>>::finish",first)
    second=once(write,finish,(1,2))
    application=once(">>::serve::<confined_producer::Producer",second)
    _,_,once=function("confined_boundary::server::start::<")
    configuration=once("confined_boundary::preimage::configuration")
    draw=once("<confined_tee::noise::Primitives>::keypair",configuration)
    deployment=once("confined_boundary::preimage::deployment",draw)
    binding=once("confined_boundary::preimage::binding",deployment)
    responder=once(">::build_responder",binding)
    evidence=once("as confined_tee::channel::EvidenceProvider>::evidence",responder)
    _,_,once=function("as confined_tee::channel::EvidenceProvider>::evidence")
    nsm=once("driver::nsm_process_request")
    return dict(service_sha256=pin["sha256"],
        ordered_handshake_calls=[hex(site) for site in (nonce,start,encode,offer,first,finish,second,application)],
        ordered_start_calls=[hex(site) for site in (configuration,draw,deployment,binding,responder,evidence)], once_per_reached_invocation={k:hex(v) for k,v in
        dict(dispatch=dispatch,build_responder=responder,evidence=evidence,nsm_request=nsm,fork=fork,worker_session=worker,bind=bind,accept=accept,serve_model=handle,
             start=start,serve_ready=application).items()},worker_edge=hex(target(branch)),
        checker_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest())


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("service",type=Path)
    print(json.dumps(check(p.parse_args().service),indent=2,sort_keys=True))
