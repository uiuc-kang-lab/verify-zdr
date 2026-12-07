"""Count the enrolled supervised worker's own instructions under its actual control outcomes."""
from itertools import product

from check_cache import instructions
from check_bpe_tables_native import indirect_target
from check_wipe import block


def trace(body, edges):
    pc=min(body)
    n=0
    while True:
        nxt,op=body[pc]
        n+=1
        if op=="ret":
            return n
        if op.startswith("j") and (op.startswith("jmp ") or edges[pc-min(body)]):
            nxt=int(op.split()[1],16)
        pc=nxt


def helper_counts(image, code):
    from check_packet_clock_kernel import instructions as region

    # SysV entry RSP is 8 modulo 16. The six pushes and 0x888 frame
    # leave RSP aligned. The copy target ends in C and the wipes in 8.
    b = min(code)
    block(code,b,"push %rbp\npush %r15\npush %r14\npush %r13\npush %r12\npush %rbx\nsub $0x888,%rsp")
    assert not any(op.startswith(("push", "pop")) or op.endswith(",%rsp")
                   for pc,(_,op) in code.items() if b+0x11 <= pc < b+0x354)
    # Helpers' exact bytes are also bound in the enrolled append and wipe checks.
    by_name = {name:pc for pc,name in image.names.items() if name in ("memcpy","memset")}
    def sites(symbol,start,end):
        base=by_name[symbol]
        return len(region(image.path,base+start,base+end))
    # 4 one-byte copies align offset 0x4c. The remaining 1048 bytes take
    # exactly 131 MOVSQ elements and no byte tail. REP counts as one
    # completed architectural instruction in this observation model.
    copy=sites("memcpy",0,0x11)+4*sites("memcpy",0x11,0x1d)+sites("memcpy",0x1d,0x2c)+1
    # 1044 bytes >126, destination offset 0x468 is unaligned by 8.
    # The final word and unaligned-head stores precede REP STOSQ.
    wipe=sites("memset",0,0x18)+sites("memset",0x90,0xc4)
    init=instructions(image.path,"14fp_environment9establish","t")
    valid=instructions(image.path,"14fp_environment5valid","t")
    assert init[min(init)+0x21][1]==f"call {min(valid):x}"
    for body in (init,valid):
        assert not any(op.startswith("j") for _,op in body.values())
        assert [pc for pc,(_,op) in body.items() if op=="ret"]==[max(body)]
    assert (copy,wipe,len(init)+len(valid))==(27,22,26)

    deadline=instructions(image.path,"12PollDeadline15before_response","T")
    clock=instructions(image.path,"4time13clock_gettime","T")
    assert indirect_target(image,deadline[min(deadline)+0x3e])==min(clock)
    from check_worker_clock import routes
    clocks, errors = routes(image, deadline, clock)
    # Ordinary armed and successful clock sample. Both deadline booleans
    # use one block with CMOVE and a byte store. musl is charged separately.
    base=min(deadline)
    block(deadline,base+0x6a,f"""xor %eax,%eax
cmp %r15,0x18(%rsp)
setl %al
xor %ecx,%ecx
cmp %r14,0x10(%rsp)
setl %cl
cmove %eax,%ecx
mov %cl,0x1(%rbx)
xor %eax,%eax
jmp {base+0x5b:x}""")
    block(deadline,base+0xf,f"test %eax,%eax\nje {base+0x2c:x}")
    block(deadline,base+0x44,f"cmpl $0x1,0x8(%rsp)\njne {base+0x6a:x}")
    block(clock,min(clock)+0x15,f"cmp $0xffffffff,%eax\nje {min(clock)+0x26:x}")
    deadline_ok=trace(deadline,{0x11:True,0x49:True})+trace(clock,{0x18:False})
    return (copy,wipe,len(init)+len(valid),deadline_ok), clocks, errors


def cancellation_routes(image):
    code=instructions(image.path,"12PollDeadline9cancelled","T")
    b=min(code)
    block(code,b+5,f"mov 0x70(%rdi),%eax\ntest %eax,%eax\nje {b+0x25:x}")
    block(code,b+0x25,f"mov 0x40(%rdi),%eax\ntest %eax,%eax\njne {b+0x6e:x}")
    block(code,b+0x2c,f"cmpb $0x1,0x38(%rdi)\njne {b+0x8a:x}")
    block(code,b+0x81,f"mov %rbx,%rdi\ncmpb $0x1,0x38(%rdi)\nje {b+0x32:x}")
    # Only the result tag controls this branch. Both values of the
    # cancellation bit go through the same load, mask and return.
    block(code,b+0x8a,"movzbl 0x39(%rdi),%eax\nand $0x1,%al\nadd $0x10,%rsp\npop %rbx\nret")
    block(code,b+0x3b,f"""mov %eax,%ecx
and $0x3,%ecx
lea -0x2(%rcx),%edx
cmp $0x2,%edx
jb {b+0x64:x}
test %rcx,%rcx
je {b+0x64:x}""")
    targets={0x1d:"5Error3new",0x35:"consts5ErrnoE4from",0x5e:"11CustomOwner",0x7c:"once_lock"}
    assert {pc-b for pc,(_,op) in code.items() if op.startswith("call ")}==targets.keys()
    for off,name in targets.items():
        pc=b+off
        op=code[pc][1]
        target=indirect_target(image,code[pc]) if "*" in op else int(op.split()[1],16)
        assert name in image.names[target]
    costs={}
    for phase in ("Unavailable","Cached","Initialize"):
        for tag,label in ((None,"Bool"),(0,"Tag0"),(1,"Tag1"),(2,"Tag23"),(3,"Tag23")):
            if phase=="Unavailable" and tag is None:
                continue
            edges={0xa:phase!="Unavailable",0x2a:phase=="Initialize",0x30:tag is None,
                   0x88:tag is not None,0x46:tag in (2,3),0x4b:tag==0}
            n=trace(code,edges)
            key=phase+label
            assert key not in costs or costs[key]==n
            costs[key]=n
    return costs


def count_routes(code, codec_counts, helpers):
    b = min(code)
    # recv tag is separate from its 1052-byte payload, which starts at +0x469.
    block(code,b+0x14,"mov (%rdi),%rbx")
    block(code,b+0x2b,f"test %rbx,%rbx\nje {b+0x4d:x}\ncmp $0x1,%ebx\njne {b+0x65:x}")
    for pc, branch, target in ((0x3e,"jne",0x7c),(0x56,"jne",0x7c),(0x6e,"je",0x270)):
        block(code,b+pc,f"cmpb $0x1,0x468(%rsp)\n{branch} {b+target:x}")
    block(code,b+0x99,f"test %al,%al\nje {b+0x244:x}")
    block(code,b+0x1f2,f"""cmpb $0x1,0x28(%rsp)
jne {b+0x28e:x}
mov 0x30(%rsp),%rax
mov %eax,%ecx
and $0x3,%ecx
lea -0x2(%rcx),%edx
cmp $0x2,%edx
mov 0x20(%rsp),%rdi
jb {b+0x240:x}
test %rcx,%rcx
je {b+0x240:x}""")
    for begin,loop in ((0x244,0x250),(0x2eb,0x2f0)):
        assert code[b+begin][1]=="xor %eax,%eax"
        block(code,b+loop,"\n".join(f"movb $0x0,{disp:#x}(%rsp,%rax,1)" for disp in range(0x4c,0x50))+
              f"\nadd $0x4,%rax\ncmp $0x41c,%rax\njne {b+loop:x}")
    block(code,b+0x270,f"cmp $0x2,%ebx\nje {b+0x286:x}\ncmp $0x1,%ebx\njne {b+0x32d:x}")
    block(code,b+0x310,f"cmp $0x2,%ebx\nmov 0x40(%rsp),%r14\nje {b+0x326:x}\ncmp $0x1,%ebx\njne {b+0x32d:x}")
    block(code,b+0x32d,f"lock decq 0x208(%r14)\njne {b+0x354:x}")
    block(code,b+0x33f,f"mov $0x1,%al\nxchg %al,0x210(%r14)\ntest %al,%al\nje {b+0x354:x}")
    # Channel discriminator is callee-saved for this entire function.
    assert [pc-b for pc,(_,op) in code.items() if op.endswith((",%rbx",",%ebx",",%bl")) and
            op.split()[0] not in ("cmp","test")] == [0x14]

    def walk(channel, received, fp, response_tag, last, drop):
        choices = {0x2e:channel==0,0x33:channel!=1,0x46:received,0x5e:received,
                   0x76:not received,0x9b:not fp,0x1f7:response_tag is None,
                   0x212:response_tag in (2,3),0x217:response_tag==0,
                   0x273:channel==2,0x278:channel!=1,0x318:channel==2,
                   0x31d:channel!=1,0x335:not last,0x34a:not drop}
        seen_loops = {0x26e:0,0x30e:0}
        pc = b
        count = 0
        generated_at = None
        executed_calls = []
        while True:
            nxt, asm = code[pc]
            off = pc-b
            count += 1
            if asm.startswith("call "):
                executed_calls.append(off)
            if off==0x8e:
                count += helpers[0]
            elif off in (0xe4,0x124):
                count += helpers[1]
            elif off==0x94:
                count += helpers[2]
            elif off==0x1ec and response_tag is None:
                count += helpers[3]
            if off in (0xf4,0x14b):
                count += codec_counts[int(off==0x14b)]
            if off==0x114:
                assert generated_at is None
                generated_at=count
            if asm=="ret":
                if channel==0 and received and fp and response_tag is None and not last:
                    # The ready-array helper, both codecs, generate and its
                    # resets, cached cancellation, and clock dispatch have
                    # individual native summaries. No other body is entered.
                    assert executed_calls == [
                        0x4d, 0x8e, 0x94, 0xe4, 0xf4, 0x114, 0x124, 0x12f, 0x14b, 0x1ec,
                    ], "unexpected ordinary worker call"
                return count,generated_at
            if asm.startswith("j"):
                op,target = asm.split()
                if off in seen_loops:
                    seen_loops[off] += 1
                    take = seen_loops[off] < 1052//4
                else:
                    take = op=="jmp" or choices[off]
                if take:
                    nxt = int(target,16)
            pc = nxt

    return {case:walk(*case) for case in product(range(3),(False,True),(False,True),
            (None,0,1,2,3),(False,True),(False,True))}


def check(image, code, codec_counts):
    import re
    from pathlib import Path

    proof = Path(__file__).with_name("worker_instruction_count.rs").read_text()
    audited_cancel=cancellation_routes(image)
    specified_cancel={key:int(n) for key,n in re.findall(r"Cancellation::(\w+)=>(\d+)",proof)}
    if audited_cancel!=specified_cancel:
        raise ValueError("cancellation callback count differs from enrolled control paths")
    rows = {(channel,outcome):tuple(map(int,(basic,last,destroyed)))
            for channel,outcome,basic,last,destroyed in re.findall(
                r"\(Channel::(\w+),Outcome::(\w+)\)=>\((\d+),(\d+),(\d+)\),",proof)}
    if len(rows)!=18:
        raise ValueError("missing supervised-worker cost rows")
    helpers,clocks,errors=helper_counts(image,code)
    specified_clock={key:int(n) for key,n in re.findall(r"Clock::(\w+)=>(\d+)",proof)}
    # The earlier successful clock in arm() rules out the cold rows for
    # worker progress; still check their complete dispatcher arithmetic.
    if clocks != specified_clock | {"ColdVdso":34,"ColdMissingSyscall":47,"ColdVdsoSyscall":48}:
        raise ValueError(f"musl clock success costs differ: {clocks}")
    # Error rows stop at the musl return. Rust error conversion is outside
    # the worker's ordinary deadline coordinate.
    expected_errors = {
        ("CachedVdso","VdsoInvalid"):34, ("ColdVdso","VdsoInvalid"):53,
        ("CachedVdso","SyscallErr"):39, ("ColdVdso","SyscallErr"):58,
        ("CachedVdso","SyscallEnosys"):41, ("ColdVdso","SyscallEnosys"):60,
        ("CachedMissing","SyscallErr"):34, ("ColdMissing","SyscallErr"):57,
        ("CachedMissing","SyscallEnosys"):36, ("ColdMissing","SyscallEnosys"):59,
    }
    if errors!=expected_errors:
        raise ValueError(f"musl clock error costs differ: {errors}")
    # Across the ordinary worker body there is one transfer into generate.
    # The only register-indirect calls are the two memset sites whose
    # callee-saved r14 setup was validated by the parent worker checker.
    calls=[]
    first_ret=min(pc for pc,(_,op) in code.items() if op=="ret")
    for pc,insn in code.items():
        op=insn[1]
        if pc>first_ret or not op.startswith("call "):
            continue
        if op=="call *%r14":
            assert pc-min(code) in (0xe4,0x124)
            continue
        target=indirect_target(image,insn) if "*" in op else int(op.split()[1],16)
        if image.names[target].endswith("9v3_decode8generate"):
            calls.append(pc-min(code))
    assert calls==[0x114]
    prefixes={name:int(value) for name,value in re.findall(r"pub const BEFORE_GENERATE_(ARRAY|LIST|ZERO):u64=(\d+);",proof)}
    if set(prefixes)!={"ARRAY","LIST","ZERO"}:
        raise ValueError("missing generation call coordinates")
    for (channel,received,fp,tag,last,drop),(actual,generated_at) in count_routes(code,codec_counts,helpers).items():
        expected_prefix=prefixes[("ARRAY","LIST","ZERO")[channel]] if received and fp else None
        if generated_at!=expected_prefix:
            raise ValueError(f"worker generation call at {generated_at}, proof expects {expected_prefix}")
        if not received:
            result="Disconnected"
        elif not fp:
            result="FpFailure"
        elif tag is None:
            result="ResponseOk"
        else:
            result=("ErrorTag0","ErrorTag1","ErrorTag23","ErrorTag23")[tag]
        values=rows[(("Array","List","Zero")[channel],result)]
        expected=values[0 if not last else 2 if drop else 1]
        if actual!=expected:
            raise ValueError(f"supervised worker instruction count {actual} differs from proof {expected}")
    changed = code.copy()
    pc = min(code)+0x6e
    changed[pc] = code[pc][0], "cmpb $0x1,0x469(%rsp)"
    try:
        count_routes(changed,codec_counts,helpers)
    except ValueError as exc:
        if "0x469" not in str(exc):
            raise
    else:
        raise ValueError("accepted worker selection from the first private payload byte")
    # Replacing an otherwise uncharged parent instruction with a helper call
    # leaves the caller's flat count unchanged but introduces an unpriced body.
    changed = code.copy()
    pc = min(code)+0x11
    assert code[pc][1] == "mov %rdi,%r15"
    changed[pc] = code[pc][0], "call 0"
    try:
        count_routes(changed,codec_counts,helpers)
    except AssertionError as error:
        if error.args != ("unexpected ordinary worker call",):
            raise
    else:
        raise ValueError("accepted an unaccounted ordinary worker callee")
