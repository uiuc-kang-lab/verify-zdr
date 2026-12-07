"""Bind the fixed encrypted request, admission bit and worker entry in both client roles."""
import re

from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_preloaded_recipient import check_mask
from check_refused_records import (check_absolute_wait, check_input_reader,
                                  check_record_copy, check_request_paths)
from check_tokenizer_memory_calls import resolver_slots, slot
from check_wipe import block


def check_request_mask(mask):
    b = min(mask)
    # Rust bool is zero or one. After NEG the broadcast byte is 00 or ff.
    begin = block(mask,b,"""neg %sil
mov %sil,-0x1(%rsp)
lea -0x1(%rsp),%rax
movzbl -0x1(%rsp),%eax
movd %eax,%xmm0
punpcklbw %xmm0,%xmm0
pshuflw $0x0,%xmm0,%xmm0
pshufd $0x44,%xmm0,%xmm1""")
    end = max(mask)
    block(mask,end,"ret")
    for accepted in (False,True):
        check_mask(mask,accepted,begin=begin,end=end,base="rdi",start=0)


def check_cover_notice(image, write):
    from check_timed_poll import dominates
    from check_uniform_qualification import routine
    code = routine(image, "22request_with_admission", "13cover_request")
    b = min(code)
    def callee(off):
        return image.names[indirect_target(image, code[b+off])]
    def direct(off, fragment):
        _, op = code[b+off]
        call = re.fullmatch(r"call ([0-9a-f]+)",op)
        assert call and fragment in image.names[int(call[1],16)]
        return int(call[1],16)
    def call_site(fragment):
        sites = [pc-b for pc, (_,op) in code.items() if re.fullmatch(r"call [0-9a-f]+",op)
                 and fragment in image.names[int(op.split()[1],16)]]
        site, = sites
        return site
    send, read = call_site("19send_framed_request"), call_site("16read_and_deliver")
    # Both linked layouts move the send result, duplicate stdin and send
    # the same one-byte cue. Bind the actual frame slots in each layout.
    if send == 0xee:
        tag, result, ok = 0xf3, 0x35b, 0x122
        shift, arg, output, fd = 0x21, 0x1e0, 0x230, 0x60
        after_write = 0x63c
    else:
        tag, result, ok = 0xd3, 0x31b, 0x101
        shift, arg, output, fd = 0, 0x1c0, 0x1f0, 0x20
        after_write = 0x61c
    pc = block(code,b+tag,f"movzbl {result:#x}(%rsp),%ebx\ncmp $0x2,%bl")
    tag_branch = pc-b
    block(code,pc,f"jne {b+ok:x}")
    assert callee(shift+0x151).endswith("5stdio5stdin")
    assert block(code,b+shift+0x157,f"movl $0x0,{arg:#x}(%rsp)\nlea {output:#x}(%rsp),%rdi\nlea {arg:#x}(%rsp),%rsi")==b+shift+0x172
    assert callee(shift+0x172).endswith("10BorrowedFd18try_clone_to_owned")
    block(code,b+shift+0x178,f"cmpl $0x1,{output:#x}(%rsp)\njne {b+shift+0x18c:x}")
    block(code,b+shift+0x18c,f"mov {output+4:#x}(%rsp),%eax\nmov %eax,{fd:#x}(%rsp)")
    end, load = code[b+shift+0x197]
    disp = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rsi",load)
    assert disp and image.data(".rodata",end+int(disp[1],16),1)==b"A"
    assert block(code,end,f"lea {fd:#x}(%rsp),%rdi\nmov $0x1,%edx")==b+shift+0x1a8
    assert direct(shift+0x1a8,"Write9write_all")==write
    block(code,b+shift+0x1ad,f"mov %rax,%rbx\nmov {fd:#x}(%rsp),%edi")
    assert callee(shift+0x1b4)=="__libc_close"
    block(code,b+shift+0x1ba,f"test %rbx,%rbx\nje {b+after_write:x}")
    for site, edge in ((send,code[b+send][0]), (tag_branch,b+ok),
                       (shift+0x172,code[b+shift+0x172][0]), (shift+0x180,b+shift+0x18c)):
        dominates(code,b+shift+0x1a8,(b+site,edge))
    for site, edge in ((shift+0x1a8,code[b+shift+0x1a8][0]), (shift+0x1b4,code[b+shift+0x1b4][0]),
                       (shift+0x1bd,b+after_write)):
        dominates(code,b+read,(b+site,edge))
    changed = code.copy()
    branch = b+shift+0x180
    changed[branch] = code[branch][0], f"jne {b+read:x}"
    try:
        dominates(changed,b+read,(b+shift+0x1bd,b+after_write))
    except ValueError as error:
        if "unguarded call" not in str(error):
            raise
    else:
        raise ValueError("accepted a response read bypassing the owner cue")


def check_sleep_syscall(image, wait):
    from check_dispatch_send import check_kernel_args, check_cancel_returns
    wrapper = instructions(image.path,"__clock_nanosleep","t")
    w = min(wrapper)
    sleep = instructions(image.path,"14RequestRelease4wait","t")
    end, load = sleep[wait+7]
    disp, = re.fullmatch(r"mov (-?0x[0-9a-f]+)\(%rip\),%r14",load).groups()
    assert image.slots[end+int(disp,16)]==w
    internal = instructions(image.path,"__internal_syscall_cancel","t")
    c = min(internal)
    # The Rust caller supplies clock 1 and flags 1. Neither clock-id special
    # case applies. The seventh SysV argument is the x86-64 syscall number.
    block(wrapper,w,f"""cmp $0x3,%edi
je {w+0x38:x}
sub $0x10,%rsp
mov $0xfffffffa,%eax
cmp $0x2,%edi
movslq %esi,%rsi
cmove %eax,%edi
push $0xe6
xor %r9d,%r9d
xor %r8d,%r8d
movslq %edi,%rdi
call {c:x}
add $0x18,%rsp
neg %eax
ret""")
    regs = dict(rdi=1,rsi=1,rdx="target",rcx=0,r8=0,r9=0,rbx="saved register")
    check_kernel_args(image.path,"__internal_syscall_cancel",c,regs,{8:230},(230,1,1,"target",0,0,0))
    check_cancel_returns(image.path)


def check_entries(image, code, *, uniform_decode=False):
    mask = instructions(image.path,"16uniform_exchange12mask_request","t")
    check_request_mask(mask)
    changed = mask.copy()
    pc = min(mask)+0x56a
    block(mask,pc,"movd 0x418(%rdi),%xmm1")
    changed[pc] = mask[pc][0],"movd 0x414(%rdi),%xmm1"
    try:
        check_request_mask(changed)
    except ValueError:
        pass
    else:
        raise ValueError("accepted a duplicated private request word")
    prepare = min(code("16canonical_record7prepare"))
    wait = check_absolute_wait(image)
    if uniform_decode:
        check_sleep_syscall(image,wait)
        from check_dispatch_send import check_kernel_args
        close = instructions(image.path,"__libc_close","T")
        c = min(close)
        check_kernel_args(image.path,"__libc_close",c,{"rdi":"fd","rbx":"saved register"},{},
                          (3,"fd",0,0,0,0,0),entry_kind="T")
        wrapper = min(instructions(image.path,"__syscall_cancel","t"))
        block(close,c+0x15,f"call {wrapper:x}\nadd $0x18,%rsp\nret")
    for cover, name in ((False,"15genuine_request"),(True,"13cover_request")):
        caller = instructions(image.path,"12nitro_client"+name,"t")
        check_role(image,caller,cover,prepare,wait,min(mask),uniform_decode)


def check_role_waits(caller, cover, wait, checkpoint, terminal):
    """Follow every normal return, including preparation failures, through its wait."""
    base = min(caller)
    slot = 8 if cover else 16
    block(caller,base+0x19,f"mov %rcx,{slot:#x}(%rsp)\nmov %r8,{slot+8:#x}(%rsp)")
    # Branches below test the descriptor result, fixed input, P write and
    # owner decision read. Values refer to the taken and fallthrough arms.
    if cover:
        guards = {0x61:("start","descriptor","no descriptor"),
                  0x11c:("descriptor","record","incomplete record"),
                  0x1be:("record","failed cue","cue"),
                  0x2d2:("cue","prepared","missing decision")}
        reasons = {0x74:{"no descriptor"},0x2f4:{"incomplete record","failed cue","missing decision"},
                   0x3aa:{"prepared"}}
    else:
        guards = {0x5b:("start","descriptor","no descriptor"),
                  0x9e:("descriptor","prepared","incomplete record")}
        reasons = {0x67:{"no descriptor"},0xb7:{"incomplete record"},0x272:{"prepared"}}
    closes = (0x2e9,0x39f) if cover else (0xac,0x17b)
    pending = [(0,"start",False,False)]
    seen, returned = set(), set()
    while pending:
        pc, reason, closed, waited = pending.pop()
        if (pc,reason,closed,waited) in seen:
            continue
        seen.add((pc,reason,closed,waited))
        end, asm = caller[base+pc]
        op, _, arg = asm.partition(" ")
        if pc in closes:
            if closed or waited or reason in ("start","no descriptor"):
                raise ValueError("unexpected private descriptor close")
            closed = True
        if pc in reasons:
            if closed != (reason!="no descriptor"):
                raise ValueError("release wait bypasses private descriptor close")
            if asm!=f"call {wait:x}" or waited or reason not in reasons[pc]:
                raise ValueError("wrong release wait for preparation outcome")
            waited = True
        elif asm==f"call {wait:x}":
            raise ValueError("unexpected additional release wait")
        if pc==checkpoint and (not waited or reason!="prepared"):
            raise ValueError("incomplete preparation reached the checkpoint")
        if op=="ret":
            if not waited:
                raise ValueError("normal return bypasses the release wait")
            returned.add(reason)
            continue
        if pc==terminal or op=="ud2":
            continue
        fallthrough = end-base
        if pc in guards:
            initial, taken, other = guards[pc]
            if reason!=initial or op!=("je" if cover and pc==0x2d2 else "jne"):
                raise ValueError("different preparation result branch")
            successors = [(int(arg,16)-base,taken),(fallthrough,other)]
        else:
            successors = [] if op=="jmp" else [(fallthrough,reason)]
            if op.startswith("j"):
                successors.append((int(arg,16)-base,reason))
        for dest, state in successors:
            if dest in reasons and asm!=f"lea {slot:#x}(%rsp),%rdi":
                raise ValueError("release wait bypasses the timespec argument")
            if dest in closes and asm!=f"mov {(4 if cover else 8):#x}(%rsp),%edi":
                raise ValueError("different descriptor passed to close")
            pending.append((dest,state,closed,waited))
    if returned!=set.union(*reasons.values()):
        raise ValueError("missing preparation outcome at normal return")


def check_role(image, caller, cover, prepare, wait, mask, uniform_decode):
    b = min(caller)
    def direct(off):
        asm = caller[b+off][1]
        target = re.fullmatch(r"call ([0-9a-f]+)",asm)
        assert target, asm
        return int(target[1],16)

    read_off, prep_off, wipe_off, entry_off = ((0x10f,0x23d,0x499,0x522)
                                                if cover else (0x91,0x1f4,0x268,0x4e1))
    # The new client outlines its post-cutoff decoder and shortens cleanup.
    # Layout below is in offsets from the genuine/cover request entry.
    shift = (0x103 if cover else 0x143) if uniform_decode else 0
    if uniform_decode:
        wipe_off = 0x396 if cover else wipe_off
        entry_off = 0x41f if cover else 0x39b
    reader = direct(read_off)
    wipe = direct(wipe_off)
    read_body = instructions(image.path,image.names[reader],"t")
    check_input_reader(image,read_body,wipe)
    exact = int(read_body[reader+0x31][1].split()[1],16)
    if uniform_decode:
        from check_preloaded_input import check_linux_read_cursor
        name, = [k for k in image.names.values() if "18default_read_exactNtNtCsh0g7Hz38UNf_3std2fs4File" in k]
        assert image.names[exact] == name
        if not cover:
            check_linux_read_cursor(image,exact)
    wipe_body = instructions(image.path,image.names[wipe],"t")
    assert [op for _,op in wipe_body.values()] == [
        "movb $0x0,(%rdi)", *(f"movb $0x0,{i:#x}(%rdi)" for i in range(1,65)), "ret"]
    assert indirect_target(image,caller[b+prep_off]) == prepare
    target = direct(entry_off)
    expected_role = "17client_checkpoint" if cover else "18genuine_checkpoint"
    assert expected_role+"7request" in image.names[target]
    if cover:
        block(caller,b+0x102,f"""lea 0x128(%rsp),%rdi
lea 0x4(%rsp),%rsi
call {reader:x}
cmpb $0x1,0x128(%rsp)
jne {b+0x12b:x}""")
        check_record_copy(caller,0x12b,0x1a2,0x129,("%rsp",0x1c))
        end, asm = caller[b+0x1a2]
        disp, = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rsi",asm).groups()
        assert image.data(".rodata",end+int(disp,16),1)==b"P"
        write = direct(0x1b3)
        assert "Write9write_all" in image.names[write]
        if uniform_decode:
            from check_preloaded_input import check_linux_file_cursor
            check_linux_file_cursor(image,write,writing=True)
            check_cover_notice(image,write)
        block(caller,end,f"""lea 0x4(%rsp),%rdi
mov $0x1,%edx
call {write:x}
mov %rax,%r15
test %rax,%rax
jne {b+0x2db:x}""")
        block(caller,b+0x228,"""lea 0x1c(%rsp),%rdi
lea 0x53c(%rsp),%rsi
lea 0x60(%rsp),%rdx
mov %r15,%rcx""")
        decision = direct(0x2ca)
        assert "default_read_exact" in image.names[decision]
        if uniform_decode:
            assert decision == exact
        block(caller,b+0x2b0,f"""movb $0x0,0x128(%rsp)
lea 0x4(%rsp),%rdi
lea 0x128(%rsp),%rsi
mov $0x1,%edx
call {decision:x}
test %rax,%rax
je {b+0x48b-shift:x}""")
        block(caller,b+0x48b-shift,f"""movzbl 0x128(%rsp),%r15d
lea 0x1c(%rsp),%rdi
call {wipe:x}
mov 0x4(%rsp),%edi""")
        assert image.names[indirect_target(image,caller[b+0x4a2-shift])]=="__libc_close"
        block(caller,b+0x4a8-shift,f"""lea 0x8(%rsp),%rdi
call {wait:x}
test %rax,%rax
je {b+0x4c2-shift:x}""")
        block(caller,b+0x4c2-shift,f"""cmp $0x1,%r15b
sete %al
and %al,%r13b
movzbl %r13b,%r15d
lea 0x53c(%rsp),%r12
mov %r12,%rdi
mov %r15d,%esi
call {mask:x}
mov %ebp,0x268(%rsp)
lea 0x138(%rsp),%rdi
mov $0x130,%edx
mov %rbx,%rsi""")
        block(caller,b+0x500-shift,f"""mov %r12,0x128(%rsp)
movq $0x41c,0x130(%rsp)
lea 0x128(%rsp),%rsi
mov %r14,%rdi
mov %r15d,%edx
call {target:x}""")
        edges = ((0x10f,0x114),(0x11c,0x12b),(0x1b3,0x1b8),(0x1be,0x1c4),
                 (0x23d,0x243),(0x2ca,0x2cf),(0x2d2,0x48b-shift),(0x4ad-shift,0x4b2-shift),
                 (0x4b5-shift,0x4c2-shift),(0x4de-shift,0x4e3-shift))
        copy,terminal = 0x4fa-shift,(0x4ff if uniform_decode else 0x5ff)
    else:
        ids,record,wire = (0x128,0xac,0x53c) if uniform_decode else (0x130,0xa8,0x54c)
        session,release_slot = ("rbx","r14") if uniform_decode else ("r14","rbx")
        result = 0x20 if uniform_decode else 0xa8
        block(caller,b+0x84,f"""lea {ids:#x}(%rsp),%rdi
lea 0x8(%rsp),%rsi
call {reader:x}
cmpb $0x1,{ids:#x}(%rsp)
jne {b+0xeb:x}""")
        check_record_copy(caller,0xeb,0x177,ids+1,("%rsp",record))
        block(caller,b+0x1d9,f"""lea {record:#x}(%rsp),%rdi
lea {wire:#x}(%rsp),%r15
lea 0x20(%rsp),%rdx
mov %r15,%rsi
mov %r12,%rcx""")
        block(caller,b+0x260,f"""lea {record:#x}(%rsp),%rdi
call {wipe:x}
lea 0x10(%rsp),%rdi
call {wait:x}
test %rax,%rax
je {b+0x48b-shift:x}""")
        block(caller,b+0x48b-shift,f"""movzbl %r12b,%r12d
mov %r15,%rdi
mov %r12d,%esi
call {mask:x}
mov %ebp,{ids+0x140:#x}(%rsp)
lea {ids+16:#x}(%rsp),%rdi
mov $0x130,%edx
mov %{session},%rsi""")
        block(caller,b+0x4b7-shift,f"""mov %r15,{ids:#x}(%rsp)
movq $0x41c,{ids+8:#x}(%rsp)
lea {result:#x}(%rsp),%rdi
lea {ids:#x}(%rsp),%rdx
mov %{release_slot},%rsi
mov %r12d,%ecx
call {target:x}""")
        edges = ((0x91,0x96),(0x9e,0xeb),(0x1f4,0x1fa),(0x272,0x277),
                 (0x27a,0x48b-shift),(0x495-shift,0x49a-shift))
        copy,terminal = 0x4b1-shift,(0x5db if uniform_decode else 0x912)
    # These scratch wipes have public counts and preserve the preparation
    # boolean in a callee-saved register through the wait and optional cue.
    idx, accepted = ("r12","r13") if cover else ("r13","r12")
    init, head, tail = (0x215,0x250,0x290) if cover else (0x1c6,0x200,0x240)
    words, text = (0x128,0x60) if cover else (ids,0x20)
    block(caller,b+init,f"xor %{idx}d,%{idx}d")
    assert all(not op.startswith("j") and f"%{idx}" not in op for pc,(_,op) in caller.items()
               if b+init+3 <= pc < b+prep_off)
    ret = caller[b+prep_off][0]
    block(caller,ret,f"mov %eax,%{accepted}d")
    assert all("nop" in op for pc,(_,op) in caller.items() if ret+3<=pc<b+head)
    block(caller,b+head,"\n".join(
        [f"movl $0x0,{words+i:#x}(%rsp,%{idx},1)" for i in (0,4,8)]
        + [f"add $0xc,%{idx}",f"cmp $0x414,%{idx}",f"jne {b+head:x}","xor %eax,%eax"]))
    block(caller,b+tail,"\n".join(
        [f"movb $0x0,{text+i:#x}(%rsp,%rax,1)" for i in range(4)]
        + ["add $0x4,%rax","cmp $0x88,%rax",f"jne {b+tail:x}"]))
    slot(caller,copy,r"call \*(-?0x[0-9a-f]+)\(%rip\)",resolver_slots(image),"__new_memcpy_ifunc")
    assert [pc-b for pc,(_,op) in caller.items() if op == f"call {target:x}"] == [entry_off]
    end_name = image.names[indirect_target(image,caller[b+terminal])]
    assert end_name.endswith("18handle_alloc_error" if cover or uniform_decode else "16slice_index_fail")
    if uniform_decode:
        source = 0x60 if cover else 0xc
        dest = 0x128 if cover else 0x20
        clone = 0x53 if cover else 0x50
        assert image.names[indirect_target(image,caller[b+0x38])].endswith("5stdio5stdin")
        assert block(caller,b+0x3e,f"movl $0x0,{source:#x}(%rsp)\nlea {dest:#x}(%rsp),%rdi\nlea {source:#x}(%rsp),%rsi")==b+clone
        assert image.names[indirect_target(image,caller[b+clone])].endswith("10BorrowedFd18try_clone_to_owned")
        saved_fd = 4 if cover else 8
        success = b+(0xf7 if cover else 0x7c)
        block(caller,caller[b+clone][0],f"cmpl $0x1,{dest:#x}(%rsp)\njne {success:x}")
        block(caller,success,f"mov {dest+4:#x}(%rsp),%eax\nmov %eax,{saved_fd:#x}(%rsp)\nlea 0x128(%rsp),%rdi\nlea {saved_fd:#x}(%rsp),%rsi\ncall {reader:x}")
        for site in ((0x2e9,0x39f) if cover else (0xac,0x17b)):
            assert image.names[indirect_target(image,caller[b+site])]=="__libc_close"
        check_role_waits(caller,cover,wait,entry_off,terminal)
        # Jump over the argument and wait on descriptor failure. Successful sends are intact.
        changed = caller.copy()
        site = b+(0x67 if cover else 0x5d)
        after_wait = caller[b+(0x74 if cover else 0x67)][0]
        changed[site] = caller[site][0],f"jmp {after_wait:x}"
        try:
            check_role_waits(changed,cover,wait,entry_off,terminal)
        except ValueError as error:
            if "normal return bypasses" not in str(error):
                raise
        else:
            raise ValueError("accepted a missing failure-path wait")
        # Skip the close only after an incomplete private read.
        site = b+(0x2e9 if cover else 0xac)
        changed = caller.copy()
        changed[site-4] = caller[site-4][0],f"jmp {caller[site][0]:x}"
        try:
            check_role_waits(changed,cover,wait,entry_off,terminal)
        except ValueError as error:
            if "bypasses private descriptor close" not in str(error):
                raise
        else:
            raise ValueError("accepted an unclosed input before release")
    check_request_paths(caller,edges,entry_off,terminal)
    # Divert an earlier failure edge straight to the real request call.
    # Its presence in the binary alone cannot establish correct masking.
    changed = caller.copy()
    branch = b + (0x11c if cover else 0x9e)
    nxt, asm = caller[branch]
    assert asm.startswith("jne ")
    changed[branch] = nxt,f"jne {b+entry_off:x}"
    try:
        check_request_paths(changed,edges,entry_off,terminal)
    except ValueError as error:
        assert "bypasses" in str(error)
    else:
        raise ValueError("accepted a request bypassing its mask and release wait")
