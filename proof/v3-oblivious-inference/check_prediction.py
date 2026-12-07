"""Check native logit choice, saved predictions and the final V3 Reply fields."""
import argparse
import hashlib
from pathlib import Path
import subprocess

from check_cache import instructions
from check_embedding import SERVICE
from check_token import Lift, bv, resize
from check_wipe import block
from check_wire import evaluator


def check(path,z3):
    if hashlib.sha256(path.read_bytes()).hexdigest()!=SERVICE:
        raise ValueError("different service")
    code=instructions(path,"9v3_decode8generate","T")
    m=Lift()
    m.lines[0]="(set-logic QF_FPBV)"
    def equal(a,b): return f"(= {a} {b})"
    def word(x): return bv(x,32)
    def key(x):
        signed=f"(ite (bvslt {x} #x00000000) (bvnot {x}) (bvor {x} #x80000000))"
        return f"(ite (= {x} #x80000000) #x80000000 {signed})"
    def finite(x): return f"(bvult (bvand {x} #x7fffffff) #x7f800000)"
    def byte(condition): return f"(ite {condition} #x01 #x00)"
    def expect(reg,n,value):
        m.checks.append(equal(m.read(reg,n),value))

    block(code,0x4a07e,"mov %r9,%r15\nmov %r8,%r14\nmov %rcx,0x10(%rsp)\nmov %rdx,0x20(%rsp)\nmov %rsi,%rbx\nmov %rdi,0x40(%rsp)")
    block(code,0x4a0f7,"xor %r8d,%r8d\nmovq $0x0,0x18(%rsp)\nxor %ebp,%ebp\nmovl $0x0,0xc(%rsp)\nxor %edi,%edi\njmp 4a17f")
    block(code,0x4a172,"cmp $0x106,%rbp\nje 4a2dd")
    current=m.var("current",32)
    m.write("(%r14)",current,32)
    m.block(code,0x4a1f6,0x4a222)
    block(code,0x4a222,"cmp $0x1,%r15\nje 4a120")
    m.block(code,0x4a22c,0x4a24f)
    expect("%al",8,byte(finite(current)))
    expect("%esi",32,key(current))
    expect("%ebx",32,word(0))
    expect("%rcx",64,bv(1,64))

    previous=m.var("previous",32)
    best=m.var("best",32)
    index=m.var("index",64)
    valid=m.var("prefix_valid",1)
    m.state.clear()
    for reg,value,n in (("%esi",key(previous),32),("%ebx",best,32),
                        ("%rcx",index,64),("%eax",resize(valid,1,32),32),
                        ("(%r14,%rcx,4)",current,32)):
        m.write(reg,value,n)
    m.block(code,0x4a250,0x4a2cc)
    take=f"(bvugt {key(current)} {key(previous)})"
    expect("%ebx",32,f"(ite {take} {resize(index,64,32)} {best})")
    expect("%esi",32,f"(ite {take} {key(current)} {key(previous)})")
    expect("%al",8,byte(f"(and (= {valid} #b1) {finite(current)})"))
    # Finite score order is IEEE numerical order, including the equal signed zeros.
    higher=f"(fp.gt ((_ to_fp 8 24) {current}) ((_ to_fp 8 24) {previous}))"
    m.checks.append(f"(=> (and {finite(current)} {finite(previous)}) (= {take} {higher}))")
    block(code,0x4a2cc,"inc %rcx\ncmp %rcx,%r15\njne 4a250\njmp 4a120")

    # Keep the actual feedback mask and saved first-token fields across the
    # step and prediction. The ABI and the vocabulary body preserve R12.
    m.state.clear()
    first,second,prediction=(m.var(name,32) for name in ("first","second","prediction"))
    first_ok,second_ok,ok=(m.var(name,1) for name in ("first_ok","second_ok","ok"))
    round_id,used=(m.var(name,64) for name in ("round_id","used"))
    for reg,value,n in (("%edi",first,32),("%r8d",resize(first_ok,1,32),32),
                        ("0xc(%rsp)",second,32),("0x18(%rsp)",resize(second_ok,1,64),64),
                        ("%rbp",round_id,64),("0x10(%rsp)",used,64)):
        m.write(reg,value,n)
    m.block(code,0x4a197,0x4a1e5)
    m.write("%ebx",prediction,32)
    m.write("%eax",resize(ok,1,32),32)
    m.block(code,0x4a120,0x4a172)
    at_first=f"(= (bvadd {round_id} {bv(1,64)}) {used})"
    def eos(token): return f"(or (= {token} {word(151643)}) (= {token} {word(151645)}))"
    feedback=f"(and (= {round_id} {used}) (= {first_ok} #b1) (not {eos(first)}))"
    expect("%edi",32,f"(ite {at_first} {prediction} {first})")
    expect("0xc(%rsp)",32,f"(ite {feedback} {prediction} {second})")
    expect("%r8b",8,byte(f"(or (= {first_ok} #b1) (and {at_first} (= {ok} #b1)))"))
    expect("0x18(%rsp)",8,byte(f"(or (= {second_ok} #b1) (and {feedback} (= {ok} #b1)))"))

    # Induction over the public schedule, allowing every dummy prediction
    # and its validity bit to vary independently of the two genuine rounds.
    a,b=(m.var(name,32) for name in ("genuine_first","genuine_next"))
    a_ok,b_ok=(m.var(name,1) for name in ("genuine_first_ok","genuine_next_ok"))
    cont=f"(and (= {a_ok} #b1) (not {eos(a)}))"
    def saved_state(i):
        have_first=f"(bvuge {i} {used})"
        have_second=f"(and (bvugt {i} {used}) {cont})"
        return (f"(ite {have_first} {a} {word(0)})",f"(ite {have_second} {b} {word(0)})",
                f"(ite {have_first} {a_ok} #b0)",f"(ite {have_second} {b_ok} #b0)")
    prior=(first,second,first_ok,second_ok)
    genuine=f"(and (=> {at_first} (and (= {prediction} {a}) (= {ok} {a_ok}))) (=> {feedback} (and (= {prediction} {b}) (= {ok} {b_ok}))))"
    domain=f"(and (bvuge {used} {bv(1,64)}) (bvule {used} {bv(261,64)}))"
    def same(left,right): return "(and "+" ".join(equal(x,y) for x,y in zip(left,right))+")"
    zero=(word(0),word(0),"#b0","#b0")
    m.checks.append(f"(=> {domain} {same(saved_state(bv(0,64)),zero)})")
    successor=(m.read("%edi",32),m.read("0xc(%rsp)",32),m.read("%r8b",1),m.read("0x18(%rsp)",1))
    premises=f"(and {domain} (bvult {round_id} {bv(262,64)}) {same(prior,saved_state(round_id))} {genuine})"
    m.checks.append(f"(=> {premises} {same(successor,saved_state(m.read('%rbp',64)))})")
    terminal=(a,f"(ite {cont} {b} {word(0)})",a_ok,f"(ite {cont} {b_ok} #b0)")
    m.checks.append(f"(=> {domain} {same(saved_state(bv(262,64)),terminal)})")

    # At cleanup the caller saves the first token and validity in callee-saved
    # registers. The second pair is live in the two frame slots.
    block(code,0x4a2dd,"mov %r8,%r13\nmov %rdi,%r12")
    m.state.clear()
    for reg,value,n in (("%r12d",first,32),("%r13d",resize(first_ok,1,32),32),
                        ("0xc(%rsp)",second,32),("0x18(%rsp)",resize(second_ok,1,64),64)):
        m.write(reg,value,n)
    m.block(code,0x4a33b,0x4a3ca)
    good=f"(and (= {first_ok} #b1) (or {eos(first)} (= {second_ok} #b1)))"
    expect("(%rax)",32,f"(ite {good} {first} {word(0)})")
    expect("0x4(%rax)",32,f"(ite (and {good} (not {eos(first)})) {second} {word(0)})")
    expect("0x8(%rax)",32,f"(ite {good} (ite {eos(first)} {word(1)} {word(2)}) {word(0)})")
    expect("0xc(%rax)",8,byte(good))
    # The evaluator hands its stack Reply directly to the fixed-width
    # encoder. Link the generator stores to the encoder's field loads.
    reply=[m.read(slot,n) for slot,n in (("(%rax)",32),("0x4(%rax)",32),
                                         ("0x8(%rax)",32),("0xc(%rax)",8))]
    evaluator(path)
    caller=instructions(path,"7v3_wire8evaluateNCNvCsdUTkie3h6CB_13nitro_service3runs_0EBX_","t")
    admitted=m.var("admitted",1)
    status=m.var("poll_status",32)
    events=m.var("returned_events",16)
    m.state.clear()
    m.write("%r14d",resize(admitted,1,32),32)
    m.write("%eax",status,32)
    m.write("0xe(%rsp)",events,16)
    m.block(caller,0x11f3e,0x11f5d)
    stop=f"(or (bvslt {status} #x00000000) (distinct (bvand {events} #x2038) #x0000))"
    accepted=f"(and (= {admitted} #b1) (not {stop}))"
    expect("%esi",32,f"(ite {accepted} {word(1)} {word(0)})")
    permission=m.read("%esi",32)
    m.state.clear()
    for slot,value,n in zip(("(%rdi)","0x4(%rdi)","0x8(%rdi)","0xc(%rdi)"),reply,(32,32,32,8)):
        m.write(slot,value,n)
    m.write("%esi",permission,32)
    encoder=instructions(path,"7v3_wire12encode_reply","T")
    m.block(encoder,0x48a70,0x48a74)
    block(encoder,0x48a74,"movl $0x31413356,(%rdx)")
    m.block(encoder,0x48a7a,0x48abe)
    block(encoder,0x48abe,"ret")
    def network_order(x):
        parts=[f"((_ extract {i+7} {i}) {x})" for i in (0,8,16,24)]
        return f"(concat {parts[0]} (concat {parts[1]} (concat {parts[2]} {parts[3]})))"
    release=f"(and {accepted} {good})"
    for slot,value in (("0x4(%rdx)",f"(ite {eos(first)} {word(1)} {word(2)})"),
                       ("0x8(%rdx)",first),("0xc(%rdx)",f"(ite {eos(first)} {word(0)} {second})")):
        expect(slot,32,network_order(f"(ite {release} {value} {word(0)})"))
    script="\n".join(m.lines+["(check-sat)",f"(assert (not (and {' '.join(m.checks)})))","(check-sat)"])
    result=subprocess.run([z3,"-in"],input=script,text=True,capture_output=True,check=True)
    if result.stdout.splitlines()!=["sat","unsat"]:
        raise ValueError("native prediction differs from specification: "+result.stdout)
    print("argmax initialization and induction, finite validity, saved tokens and reply masks checked")


if __name__=="__main__":
    cli=argparse.ArgumentParser(description=__doc__)
    cli.add_argument("service",type=Path)
    cli.add_argument("z3",type=Path)
    args=cli.parse_args()
    check(args.service,args.z3)
