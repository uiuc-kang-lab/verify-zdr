"""Follow the common stack latch from the role switch to the placed release thread."""
import re

from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_generation_value import forwarded
from check_timed_poll import dominates, dominates_any
from check_sqrt import output
from check_wipe import block


def entry_deadline(image, routine, request, req, run_call, genuine):
    # LLVM inlines the successful monotonic clock conversion in one role.
    # Check both instruction sequences and their success edges into run().
    if genuine:
        pc = block(request, req+0x38c, """movaps %xmm0,0x10(%rsp)
lea 0x10(%rsp),%rsi
mov $0x1,%edi""")
        assert image.names[indirect_target(image,request[pc])] == "__clock_gettime"
        block(request, req+0x3a1, f"test %eax,%eax\nje {req+0x3d2:x}")
        block(request, req+0x3d2, f"""imul $0x3b9aca00,0x10(%rsp),%rcx
add 0x18(%rsp),%rcx
mov 0x8(%rsp),%rax
cmp %rcx,%rax
jbe {req+0x426:x}""")
        edges = ((0x383,0x389),(0x3a3,0x3d2),(0x3e8,0x3ea))
        late = req+0x426
    else:
        clock, body = routine("19public_notification12monotonic_ns")
        pc = block(body, clock+0xc,"mov %rsp,%rsi\nmov $0x1,%edi")
        assert image.names[indirect_target(image,body[pc])] == "__clock_gettime"
        block(body,clock+0x1a,f"test %eax,%eax\nje {clock+0x50:x}")
        block(body,clock+0x50,"""imul $0x3b9aca00,(%rsp),%rdx
add 0x8(%rsp),%rdx
xor %eax,%eax
add $0x10,%rsp
pop %rbx
ret""")
        block(request,req+0x22d,f"""call {clock:x}
mov %rdx,%r15
test $0x1,%al
jne {req+0x293:x}
cmp %r15,%rbp
jbe {req+0x279:x}""")
        edges = ((0x22b,0x22d),(0x237,0x239),(0x23c,0x23e))
        late = req+0x279
    after,load = request[late]
    delta = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rsi",load)
    assert delta and image.data(".rodata",after+int(delta[1],16),25)==b"checkpoint already passed"
    pc = block(request,after,"mov $0x19,%edx\nmov $0x2a,%edi")
    assert "5Error3new" in image.names[indirect_target(image,request[pc])]
    for before,after in edges:
        dominates(request,run_call,(req+before,req+after))


def release_wait(image,routine):
    arm, code = routine("14RequestRelease20after_authentication")
    call = block(code,arm+0x11,"mov %rsp,%rsi\nmov $0x1,%edi")
    assert image.names[indirect_target(image,code[call])] == "__clock_gettime"
    block(code,arm+0x1f,f"test %eax,%eax\nje {arm+0x55:x}")
    block(code,arm+0x55,f"""mov (%rsp),%rax
inc %rax
jo {arm+0x8a:x}
mov 0x8(%rsp),%rcx
mov %rax,0x8(%rbx)
mov %rcx,0x10(%rbx)
xor %eax,%eax
mov %rax,(%rbx)""")
    wait, code = routine("14RequestRelease4wait")
    end,load = code[wait+7]
    delta = re.fullmatch(r"mov (-?0x[0-9a-f]+)\(%rip\),%r14",load)
    assert delta and "clock_nanosleep" in image.names[image.slots[end+int(delta[1],16)]]
    block(code,wait+4,"mov %rdi,%rbx")
    block(code,wait+0x10,f"""mov $0x1,%edi
mov $0x1,%esi
mov %rbx,%rdx
xor %ecx,%ecx
call *%r14
cmp $0x4,%eax
je {wait+0x10:x}
test %eax,%eax
jne {wait+0x35:x}
xor %eax,%eax""")
    return wait


def wait_before_checkpoint(body,target,call,wait,genuine):
    if genuine:
        sites = ((0x193,0x1a0,0x2fa),(0x2e7,0x2f4,0x2fa),(0x404,0x411,0x41e))
    else:
        sites = ((0xa4,0xb1,0x413),(0x400,0x40d,0x413),(0x4f9,0x50b,0x518))
    edges = []
    for invoke,test,ok in sites:
        end = block(body,target+invoke,f"lea 0x20(%rsp),%rdi\ncall {wait:x}\ntest %rax,%rax")
        if end!=target+test:
            assert block(body,end,"mov 0x8(%rsp),%r14")==target+test
        dominates(body,target+test,(target+invoke,body[target+invoke][0]))
        after,branch = body[target+test]
        if after==target+ok:
            assert branch.startswith("jne ")
        else:
            assert branch==f"je {target+ok:x}"
        edges.append((target+test,target+ok))
    dominates_any(body,call,edges)


def request_worker(image,routine,scoped,spawn_site,checkpoint,genuine):
    spawn,allocation = routine("_RINvNtNtCsh0g7Hz38UNf_3std6thread9lifecycle15spawn_uncheckedNCNCINvNt",
                               checkpoint+"3run")
    block(scoped,spawn_site,f"call {spawn:x}")
    end,asm = allocation[spawn+0x220]
    address = re.fullmatch(r"lea (0x[0-9a-f]+)\(%rip\),%rcx",asm)
    assert address
    vtable = end+int(address[1],16)
    call = block(allocation,end,"mov %rcx,0x10(%rax)\nmov %r15,%rdi\nmov %rax,%rsi")
    assert image.names[indirect_target(image,allocation[call])].endswith("6Thread3new")
    shim,code = routine("_RNSNvYNCINvNtNt",checkpoint+"3run","9call_once6vtable")
    assert image.slots[vtable+24]==shim
    entry,worker = routine("begin_short_backtraceNCNCINvNt",checkpoint+"3run")
    block(code,shim+0x4d,f"call {entry:x}")
    protocol,caller = routine("22request_with_admission",
                              "7requestB15_" if genuine else "13cover_request00")
    block(worker,entry+(0x43 if genuine else 0x44),f"call {protocol:x}")
    writer,_ = routine("19send_framed_request")
    block(caller,protocol+(0xee if genuine else 0xef),f"call {writer:x}")


def preparation_pointer(body,target,end,genuine):
    # The successful preparation paths spill the borrowed address while
    # clearing token arrays. Prove the indexed clears stay above the spill
    # before using the caller's conservative pointer-transfer analysis.
    frame,spill = (0xca8,0x18) if genuine else (0xc88,8)
    block(body,target+0xa,f"sub ${frame:#x},%rsp")
    simple = body.copy()
    loops = ((0x269,0x270,0x478),(0x3d0,0x3e0,0x60)) if genuine else (
        (0x37e,0x380,0x874),(0x4c0,0x4c2,0x460))
    for reset,first,base in loops:
        cursor = block(body,target+reset,"xor %eax,%eax")
        if cursor!=target+first:
            nxt,asm = body[cursor]
            assert nxt==target+first and ("nopw " in asm or asm=="mov 0x18(%rsp),%r12")
        cursor = target+first
        # 0x414 is a multiple of 12, so RAX ranges from 0 through 0x408.
        assert spill+8<=base and base+0x414<=frame
        for offset in (0,4,8):
            nxt = block(body,cursor,f"movl $0x0,{base+offset:#x}(%rsp,%rax,1)")
            simple[cursor] = (nxt,"nop")
            cursor = nxt
        branch = block(body,cursor,"add $0xc,%rax\ncmp $0x414,%rax")
        block(body,branch,f"jne {target+first:x}")
        for pc,(_,op) in body.items():
            if op.startswith("j"):
                dest=int(op.split()[1],16)
                if target+reset<dest<=branch:
                    assert pc==branch and dest==target+first
    borrowed_pointer(simple,end,"rdi","rsi" if genuine else "rdi",spill-frame-48)


def borrowed_pointer(body,end,source,result,slot=0):
    simple = body.copy()
    for pc,(nxt,op) in body.items():
        # These arithmetic operations change only the explicit destination
        # and flags. Either candidate can win a conditional move.
        if re.fullmatch(r"(?:cmovae %\w+,|neg |(?:shr|shl) \$0x[0-9a-f]+,|imul \$0x[0-9a-f]+,[^,]+,)%\w+",op):
            simple[pc] = (nxt,"mov $0x0,"+re.search(r"(%\w+)$",op)[1])
    forwarded(simple,end,source,result,slot)



def role_selection(image):
    entry = instructions(image.path,"12nitro_client4main","t")
    main = min(entry)
    fail = main+0x5a8
    assert image.names[indirect_target(image,entry[fail])].endswith("18handle_alloc_error")
    def target(offset,fragment):
        op,addr=entry[main+offset][1].split()
        assert op=="call" and fragment in image.names[int(addr,16)]
        return int(addr,16)
    auth = target(0x44e,"8protocol13connect_nitro")
    arm = target(0x4bb,"14RequestRelease20after_authentication")
    block(entry,main+0x44e,f"""call {auth:x}
movzbl 0x1b3(%rsp),%r12d
mov 0x90(%rsp),%r13
cmp $0x2,%r12b
je {main+0x3f4:x}""")
    block(entry,main+0x4bb,f"call {arm:x}\ncmpl $0x1,0x90(%rsp)\njne {main+0x4ef:x}")
    end,load = entry[main+0x507]
    off = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rsi",load)
    assert off and image.data(".rodata",end+int(off[1],16),22)==b"V3_TRUSTED_CLIENT_ROLE"
    block(entry,end,"lea 0x70(%rsp),%rdi\nmov $0x16,%edx")
    assert "3env3var5inner" in image.names[indirect_target(image,entry[main+0x518])]
    block(entry,main+0x51e,f"""mov 0x70(%rsp),%r14
test %r14,%r14
jne {main+0x5c4:x}
mov 0x80(%rsp),%rax
mov 0x88(%rsp),%rcx
cmp $0x5,%rcx
je {main+0x5ae:x}
cmp $0x7,%rcx
jne {main+0x5c4:x}
mov $0x756e6567,%ecx
xor (%rax),%ecx
mov $0x656e6975,%edx
xor 0x3(%rax),%edx
or %ecx,%edx
jne {main+0x5c4:x}""")
    block(entry,main+0x5ae,f"""mov $0x65766f63,%ecx
xor (%rax),%ecx
movzbl 0x4(%rax),%eax
xor $0x72,%eax
or %ecx,%eax
je {main+0x681:x}""")
    # Actual data accesses on opposite sides of the future latch line.
    # Require both retired operations before every reachable empty store.
    block(entry,main+0x495,"mov 0x1bc(%rsp),%eax\nmov %eax,0x3e4(%rsp)\nmov %r13,0x2b8(%rsp)")
    for pc in (main+0x495,main+0x4a3):
        dominates(entry,main+0x4ff,(pc,entry[pc][0]),(fail,))
    for src,dst in ((0x468,0x46a),(0x4c8,0x4ef),(0x4ff,0x507)):
        dominates(entry,main+0x518,(main+src,main+dst),(fail,))
    for site,name,edges in ((0x594,"15genuine_request",((0x546,0x548),(0x559,0x55b))),
                            (0x6ba,"13cover_request",((0x540,0x5ae),(0x5be,0x681)))):
        target(site,"12nitro_client"+name)
        for src,dst in ((0x526,0x52c),*edges):
            dominates(entry,main+site,(main+src,main+dst),(fail,))


def check(image, routine, start):
    role_selection(image)
    main, entry = routine("_RNvCsfVNazKy7dJv_12nitro_client4main")
    block(entry,main,"""push %rbp
mov %rsp,%rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
and $0xffffffffffffffc0,%rsp
sub $0x4c0,%rsp""")
    # The only further stack adjustment is the straight-line return. Neither
    # role changes the owning frame between initialization and pointer passing.
    last = block(entry,main+0x10c,"""lea -0x28(%rbp),%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    assert all(not (op.startswith(("push ","pop ")) or op.endswith(",%rsp"))
               for pc,(_,op) in entry.items() if pc>=main+0x18 and not main+0x10c<=pc<last)
    reloc = output("readelf","-Wr",image.path)
    init = main+0x4ff
    after = block(entry,init,"movb $0x2,0x1c0(%rsp)")
    alloc_error = main+0x5a8
    assert image.names[indirect_target(image,entry[alloc_error])].endswith("18handle_alloc_error")
    latch, publish = routine("19public_notification","Dispatcher5latch")
    wait = release_wait(image,routine)
    for genuine in (False,True):
        checkpoint = "18genuine_checkpoint" if genuine else "17client_checkpoint"
        role = "15genuine_request" if genuine else "13cover_request"
        target, body = routine("_RNvCsfVNazKy7dJv_12nitro_client"+role)
        req, request = routine(checkpoint+"7request")
        run, owner = routine("_RINvNtCsfVNazKy7dJv_12nitro_client"+checkpoint+"3run")
        scope, scoped = routine("6scoped5scope",checkpoint+"3run")
        request_worker(image,routine,scoped,scope+(0xfb if genuine else 0xf9),checkpoint,genuine)
        # The adjacent session copy ends exactly where the latch starts.
        copy = main+(0x560 if genuine else 0x686)
        copy_call = block(entry,copy,"lea 0x90(%rsp),%rdi\nlea 0x2b8(%rsp),%rsi\nmov $0x130,%edx")
        end,op = entry[copy_call]
        arg = re.fullmatch(r"call \*(-?0x[0-9a-f]+)\(%rip\)",op)
        assert arg
        slot = end+int(arg[1],16)
        resolver = re.search(rf"^0*{slot:x}\s+\S+\s+R_X86_64_IRELATIVE\s+([0-9a-f]+)$",reloc,re.M)
        assert resolver and image.names[int(resolver[1],16)]=="__new_memcpy_ifunc"
        address = main+(0x57b if genuine else 0x6a1)
        called = block(entry,address,f"""lea 0x1c0(%rsp),%rdi
mov %r15d,%esi
lea 0x90(%rsp),%rdx
mov %r13,%rcx
mov %r12,%r8
call {target:x}""")
        dominates(entry,called-5,(init,after),(alloc_error,))
        arg = "rsi" if genuine else "rdi"
        end = target+(0x45f if genuine else 0x55d)
        block(body,end,f"call {req:x}")
        wait_before_checkpoint(body,target,end,wait,genuine)
        preparation_pointer(body,target,end,genuine)
        end = req+(0x414 if genuine else 0x262)
        block(request,end,f"call {run:x}")
        entry_deadline(image,routine,request,req,end,genuine)
        run_arg = "rcx" if genuine else "rdx"
        borrowed_pointer(request,end,arg,run_arg)
        store = run+(0x67 if genuine else 0x55)
        register = "r13" if genuine else "r12"
        block(owner,store,f"mov %{register},0x40(%rsp)")
        borrowed_pointer(owner,store,run_arg,register)
        cap = run+(0x205 if genuine else 0xe3)
        block(owner,cap,"lea 0x40(%rsp),%rax\nmov %rax,0x60(%rsp)")
        scope_call = run+(0x238 if genuine else 0x10f)
        block(owner,scope_call,f"call {scope:x}")
        dominates(owner,scope_call,(store,owner[store][0]))
        dominates(owner,scope_call,(cap,owner[cap][0]))
        closure_load = scope+(0x82 if genuine else 0x78)
        closure_reg = "r12" if genuine else "r15"
        closure_arg = "rsi" if genuine else "rdi"
        borrowed_pointer(scoped,closure_load,closure_arg,closure_reg)
        saved = "0x18" if genuine else "0x88"
        block(scoped,closure_load,f"mov 0x10(%{closure_reg}),%rax\nmov %rax,{saved}(%rsp)")
        send = scope+(0x13f if genuine else 0x146)
        block(scoped,scope+(0x134 if genuine else 0x138),f"""mov {saved}(%rsp),%rdx
mov %{'r12d' if genuine else 'r13d'},%ecx
mov %rbx,%r8
call {start:x}""")
        if genuine:
            block(scoped,scope+0x3ac,f"""mov 0x18(%rsp),%rcx
cmp %rax,0x8(%rcx)
jbe {scope+0x425:x}
mov (%rcx),%rcx
mov $0x2,%al
lock cmpxchg %bl,(%rcx)
jne {scope+0x425:x}""")
            dominates(scoped,scope+0x3bc,(scope+0x3b5,scope+0x3b7))
        else:
            block(scoped,scope+0x409,f"mov 0x88(%rsp),%rdi\ncall {latch:x}")
        assert scoped[send][1] == f"call {start:x}"
    block(publish,latch+0x86,f"""cmp %rax,0x8(%r14)
jbe {latch+0xd:x}
mov (%r14),%rcx
mov $0x2,%al
lock cmpxchg %bl,(%rcx)
jne {latch+0xd:x}""")
    dominates(publish,latch+0x91,(latch+0x8a,latch+0x8c))
    _,spawn = routine("_RNvNtNtCsfVNazKy7dJv_12nitro_client19public_notification10dispatcher5start")
    borrowed_pointer(spawn,start+0xbd,"rdx","r12")
    block(spawn,start+0xbd,"mov %r12,0x28(%rsp)\nmov %ebp,0x40(%rsp)\nmov %r15,0x30(%rsp)")
    block(spawn,start+0xeb,"lea 0x28(%rsp),%rdi\nmov %rdi,(%rsp)")
    spawn_fn = int(spawn[start+0xfd][1].split()[1],16)
    assert "15spawn_unchecked" in image.names[spawn_fn]
    print("The pre-role empty store and both role arguments use the same aligned address in main.")
