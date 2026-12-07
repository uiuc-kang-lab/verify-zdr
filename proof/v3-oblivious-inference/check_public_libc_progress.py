"""Bind the deployed IFUNC resolver/leaf fixed-point audit to run-time public projections."""
import argparse
from itertools import groupby
from pathlib import Path

from check_deployed_tokenizer_schedule import STACK_WIRE_CLIENT, schedule
from check_tokenizer_libc import check, trace_check, alignment_jumps, symbol_map
import re
from compare_response_decoder import Image

TABLE = Path(__file__).with_name("tokenizer_public_libc_table.rs")
# Fixed ABI fields occupy the low six bits; the same assignment is used by the
# formal entry constructor. Other names denote individual x86 registers/flags.
FIELDS = ("rip","rdi","rsi","rdx","rsp","df","rax","rcx","r8","r9","r10","r11","cf","zf","sf","of","k1")


def require(ok, why):
    if not ok:
        raise ValueError(why)


def collect(path):
    groups=[]
    def save(code, entries, states):
        groups.append((code,entries,states))
    require(check(Image(path,STACK_WIRE_CLIENT),export=save)==(13,12),"incomplete IFUNC audit")
    rows, displacements=schedule(path,STACK_WIRE_CLIENT)
    require(len(rows)==800 and displacements=={"cover":0x180,"genuine":0x190},"changed tokenizer invocation")
    return groups, rows


def member(name, addresses):
    parts=[f"pc=={x:#x}" for x in sorted(addresses)]
    return [f"pub closed spec fn {name}(pc:u64)->bool {{"]+[
        "    "+" || ".join(parts[i:i+6])+(" ||" if i+6<len(parts) else "") for i in range(0,len(parts),6)]+["}"]


def render(groups, rows):
    masks,bitmap,rets,reps,branches={}, {}, set(), set(), {}
    lines=["//! Generated from the e52a fixed-point transfer and native call schedule.",
           "use vstd::prelude::*;", "verus! {"]
    for family,(code,entries,states) in zip(("copy","fill"),groups):
        require(all(states[pc]==frozenset(FIELDS[:6]) for pc in entries),"changed IFUNC input facts")
        lines.extend(member(family,entries))
        for pc,facts in states.items():
            require(pc not in masks and set(facts)<=set(FIELDS),"ambiguous/unreviewed public state")
            masks[pc]=sum(1<<FIELDS.index(x) for x in facts)
            bitmap[pc//64]=bitmap.get(pc//64,0)|(1<<(pc%64))
            nxt,asm=code[pc]
            op=asm.split()[0]
            if op=="rep":
                require("rcx" in facts,"unknown REP extent")
                reps.add(pc)
            if op.startswith("j"):
                target=asm.split()[1]
                branches[pc]=(op.upper(),int(target,16)) if not target.startswith("*") else ("Indirect",FIELDS.index(target[2:]))
            if op not in {"ret","jmp"}:
                require(nxt in states and 1<=nxt-pc<=15 and not any(q in states for q in range(pc+1,nxt)),
                        "fallthrough differs from next instruction boundary")
            if code[pc][1]=="ret":
                rets.add(pc)
    lines.extend(member("returns",rets))
    lines.extend(member("repeat",reps))
    variants=sorted(set(op for op,_ in branches.values()))
    lines.append("pub enum Branch { Normal,"+",".join(n+"(u64)" for n in variants)+" }")
    lines.extend(["pub closed spec fn branch(pc:u64)->Branch {","    match pc {"])
    for pc,(op,dst) in sorted(branches.items()):
        lines.append(f"        {pc:#x}=>Branch::{op}({dst:#x}),")
    lines.extend(["        _=>Branch::Normal,","    }","}"])
    lines += ["pub closed spec fn boundary(pc:u64)->bool {","    let bits:u64=match pc/64 {"]
    lines += [f"        {p}=>{v:#x}," for p,v in sorted(bitmap.items())]
    lines += ["        _=>0,","    };","    (bits>>(pc%64))&1==1","}"]
    # Group by page to keep the SMT encoding shallow. Each range of bytes in
    # the mask map is used only after checking the exact instruction bitmap.
    lines += ["pub closed spec fn mask(pc:u64)->u32 {","    match pc/256 {"]
    for page, vals in groupby(sorted(masks),lambda x:x//256):
        runs=[(list(v)[0]%256,k) for k,v in groupby(vals,masks.get)]
        expr=f"{runs[-1][1]}"
        for i in reversed(range(len(runs)-1)):
            expr=f"if pc%256<{runs[i+1][0]} {{{runs[i][1]}}} else {{{expr}}}"
        lines.append(f"        {page}=>{expr},")
    lines+=["        _=>0,","    }","}"]
    require(all((r.operation=="memcpy")==((9<=i<792 and (i-9)%3==1) or i==794)
                for i,r in enumerate(rows)),"unexpected copy ordinal")
    # The addresses in the native proof are offsets from prepare_read's public
    # input RSP or caller-owned ID buffer. Emit the 800 actual ABI triples.
    lines+=["pub open spec fn copying(i:nat)->bool {(9<=i<792 && (i-9)%3==1) || i==794}",
            "pub open spec fn args(i:nat,sp:int,out:int)->(int,int,nat) {",
            "    let j=if i<9 {i as int} else if i<792 {9+(i-9)%3} else {i-780};","    match j as u64 {"]
    def addr(a):
        return ("sp" if a.region=="read stack" else "out")+f"{a.offset:+d}"
    for i,row in enumerate(list(rows[:12])+list(rows[792:])):
        require(row.destination.region in {"read stack","read output"},"unknown destination")
        lines.append(f"        {i}=>({addr(row.destination)},{addr(row.source) if row.source else '0'},{row.length}),")
    require(all(rows[9+(i-9)%3]==rows[i] for i in range(9,792)),"variable recognition arguments")
    lines+=["        _=>(0,0,0),","    }","}","}",""]
    return "\n".join(lines)


def negative(groups,path):
    # The same public destination and length can coexist with different copied
    # payload bytes. Lose equality of condition codes when a payload load feeds CMP.
    globals_=symbol_map(path)
    for code,entries,states in groups:
        jumps={}
        for pc,(_,op) in code.items():
            if op in ("jmp *%rcx","jmp *%rdx") and pc in states:
                owner=max(e for e in entries if e<=pc)
                jumps=alignment_jumps({k:v for k,v in code.items() if owner<=k<owner+0x2000},owner)
                break
        for pc in sorted(states):
            nxt,asm=code[pc]
            if re.fullmatch(r"cmp \$0x[0-9a-f]+,%rdx",asm) and code.get(nxt,(0,""))[1].startswith(("ja ","jb ","jbe ")):
                mutant=code.copy()
                mutant[pc]=(nxt,"cmp (%rdi),%rdx")
                try:
                    trace_check(mutant,entries,jumps,globals_)
                except ValueError as err:
                    require(f"{nxt:#x}" in str(err),"unexpected mutation failure")
                    break
                raise ValueError("accepted payload-dependent branch")
        else:
            raise ValueError("did not find a conditional length comparison")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("client",type=Path)
    cli.add_argument("--write",action="store_true")
    cli.add_argument("--negative-controls",action="store_true")
    args=cli.parse_args()
    groups,rows=collect(args.client)
    result=render(groups,rows)
    if args.write:
        TABLE.write_text(result)
    else:
        require(TABLE.read_text()==result,"different public state certificate")
    if args.negative_controls:
        negative(groups,args.client)
    print("25 IFUNC targets,",sum(len(s) for _,_,s in groups),"reachable PCs, 800 argument triples")
