"""Check the stack-latch client's fixed local input record and paired execution."""
import argparse
import json
import re
from pathlib import Path
import socket
import struct

from check_bpe_tables_native import accepted_pair, indirect_target
from check_cache import instructions
from check_timed_poll import dominates, dominates_any
from check_wipe import block
from compare_response_decoder import Image
from placed_notification_capture import check_blocking_reader, check_client_stdio, check_pair, check_public_clock_sample
from trusted_mailbox_epoch import EARLY_CUTOFF_CLIENT, PRELOADED_CLIENT, preload_client_input


def writer_controls():
    for length in (*range(66), 256):
        prompt = bytes(range(length))
        a, b = socket.socketpair()
        with a, b:
            preload_client_input(a, prompt)
            b.settimeout(2)
            frame = b.recv(65, socket.MSG_WAITALL)
            assert frame == bytes([min(length,65)]) + prompt[:64].ljust(64,b"\0")
            # The owner can still answer a control cue on this same stream.
            b.sendall(b"P")
            assert a.recv(1) == b"P"
            a.sendall(b"\x01")
            assert b.recv(1) == b"\x01"


def check_clock(image,clock,sample):
    read = block(sample,clock+0xc,"mov %rsp,%rsi\nmov $0x1,%edi")
    assert image.names[indirect_target(image,sample[read])] == "__clock_gettime"
    block(sample,clock+0x1a,f"test %eax,%eax\nje {clock+0x50:x}")
    block(sample,clock+0x50,"imul $0x3b9aca00,(%rsp),%rdx\nadd 0x8(%rsp),%rdx\nxor %eax,%eax")


def check_entry_cutoff(image, body):
    clock, sample = body("19public_notification12monotonic_ns",exact_suffix=True)
    check_clock(image,clock,sample)
    for genuine in (True,False):
        if genuine:
            base, code = body("12nitro_client18genuine_checkpoint7request")
            target,_ = body("_RINvNtCsfVNazKy7dJv_12nitro_client18genuine_checkpoint3run")
            site, late, call = 0x386,0x3dd,0x3ca
            test = f"""mov %rax,%rcx
mov %rdx,%rax
test $0x1,%cl
jne {base+0x3f4:x}
mov 0x8(%rsp),%rcx
cmp %rax,%rcx"""
            edges = ((0x384,0x386),(0x394,0x396),(0x39e,0x3a0))
        else:
            base, code = body("12nitro_client13cover_request",exact_suffix=True)
            target,_ = body("_RINvNtCsfVNazKy7dJv_12nitro_client17client_checkpoint3run")
            site, late, call = 0x6d9,0x7b4,0x723
            test = f"""mov %rdx,%r14
test $0x1,%al
jne {base+0x7ce:x}
cmp %r14,%rbx"""
            edges = ((0x6d3,0x6d9),(0x6e3,0x6e9),(0x6ec,0x6f2))
        from check_stack_notification import request_worker
        label = "18genuine_checkpoint" if genuine else "17client_checkpoint"
        run, coordinator = body("_RINvNtCsfVNazKy7dJv_12nitro_client"+label+"3run")
        if genuine:
            request_worker(image,body,coordinator,run+0x2fc,label,True)
        else:
            scope, scoped = body("6scoped5scope",label+"3run")
            block(coordinator,run+0x10f,f"call {scope:x}")
            request_worker(image,body,scoped,scope+0xed,label,False)
        block(code,base+site,f"call {clock:x}\n{test}\njbe {base+late:x}")
        block(code,base+call,f"call {target:x}")
        for src,dst in edges:
            dominates(code,base+call,(base+src,base+dst))
        # Bind the expired edge to the actual error in the pinned ELF.
        end,load = code[base+late]
        displacement = int(load.split()[1].split("(")[0],16)
        assert image.data(".rodata",end+displacement,25)==b"checkpoint already passed"
        make_error = block(code,end,"mov $0x19,%edx\nmov $0x2a,%edi")
        assert "5Error3new" in image.names[indirect_target(image,code[make_error])]


def check_handshake_io(image, auth, resolver_instruction, *, early):
    """Check the resolver, challenge writes and offer reads in effects::connect."""
    def referenced(instruction, op, register):
        end, asm = instruction
        match = re.fullmatch(op + r" (-?0x[0-9a-f]+)\(%rip\)," + register, asm)
        assert match, asm
        return end + int(match[1], 16)

    connect = instructions(image.path, image.names[auth], "t")
    if early:
        block(connect, auth+0x18, "lea 0xf0(%rsp),%rdi\nmov %rcx,%rsi\nmov %r8,%rdx")
        table = referenced(resolver_instruction, "lea", "%r8")
        call, copy, dispatch = 0x26, 0x45, 0x13b
    else:
        table = referenced(connect[auth+0x18], "lea", "%rdx")
        block(connect, auth+0x1f, "lea 0xf0(%rsp),%rdi\nmov $0x1,%esi")
        call, copy, dispatch = 0x2c, 0x4b, 0x141
    resolve = image.slots[table+24]
    assert image.names[resolve].endswith("14CryptoResolver11resolve_rng")
    resolver = instructions(image.path, image.names[resolve], "T")
    rng_table = referenced(resolver[resolve], "lea", "%rdx")
    block(resolver, resolve+7, "mov $0x1,%eax\nret")
    fill = image.names[image.slots[rng_table+24]]
    assert "5OsRng" in fill and fill.endswith("6Random14try_fill_bytes")
    start = indirect_target(image, connect[auth+call])
    assert image.names[start].endswith("11ClientStart3new")
    constructor = instructions(image.path, image.names[start], "T")
    block(constructor,start+0x16, f"""xorps %xmm0,%xmm0
movaps %xmm0,0x10(%rsp)
movaps %xmm0,(%rsp)
mov %rsi,%rdi
call *0x18(%rdx)
test %rax,%rax
je {start+0x77:x}
mov %rax,%r12
mov %rdx,%r13
mov %rsp,%rsi
mov $0x20,%edx
mov %rax,%rdi
call *0x18(%r13)
cmp $0xff,%al
je {start+0xa7:x}""")
    block(constructor,start+0xcb, "movaps (%rsp),%xmm0\nmovaps 0x10(%rsp),%xmm1\nmovups %xmm1,0x20(%rbx)\nmovups %xmm0,0x10(%rbx)")
    block(connect,auth+copy, "movups 0x100(%rsp),%xmm0\nmovaps %xmm0,0x50(%rsp)\nmovups 0x110(%rsp),%xmm0\nmovaps %xmm0,0x60(%rsp)")
    call_pc = block(connect,auth+dispatch,"lea 0x50(%rsp),%r8\nmov %rax,%r9")
    wire = int(connect[call_pc][1].split()[1],16)
    assert "7effects7connectI" in image.names[wire]
    framing = instructions(image.path, image.names[wire], "t")
    if early:
        nonce, index, stream, write_reg, header = "%r15", "%rbp", "%r13", "%rbx", "0x530"
        hold, literal, writer, header_loop, body_loop = 0x16,0x29,0x3e,0x60,0xb0
    else:
        nonce, index, stream, write_reg, header = "%r13", "%r12", "%r15", "%r14", "0x98"
        hold, literal, writer, header_loop, body_loop = 0x16,0x26,0x3c,0x60,0xb0
    block(framing,wire+hold,f"mov %r8,{nonce}")
    block(framing,wire+literal,f"movl $0x20000000,{header}(%rsp)")
    write = image.slots[referenced(framing[wire+writer], "mov", write_reg)]
    assert image.names[write].endswith("5Write5write") and "9TcpStream" in image.names[write]
    block(framing,wire+header_loop,f"""mov $0x4,%edx
sub {index},%rdx
lea (%rsp,{index},1),%rsi
add ${header},%rsi
mov {stream},%rdi
call *{write_reg}""")
    address = f"({nonce},{index},1)" if early else f"({index},{nonce},1)"
    block(framing,wire+body_loop,f"""mov $0x20,%edx
sub {index},%rdx
lea {address},%rsi
mov {stream},%rdi
call *{write_reg}""")
    classifier = "%r14" if early else "%rbx"
    classifier_load = wire + (0x45 if early else 0x43)
    target = image.slots[referenced(framing[classifier_load], "mov", classifier)]
    assert image.names[target].endswith("8protocol7io_step")
    fail = wire + (0x17f if early else 0x17d)
    for loop_pc, progress, width in ((header_loop, 0x8f, 4), (body_loop, 0xd8, 32)):
        # io_step translates the write return into progress, interrupt, or failure.
        retry = wire + loop_pc - 0x10
        end = block(framing,retry,f"cmp $0x1,%rax\njne {fail:x}\ncmp ${width:#x},{index}")
        done = wire + (0x98 if width==4 else 0xe1)
        assert block(framing,end,f"jae {done:x}")==wire+loop_pc
        write_call = wire+loop_pc+(0x16 if width==4 else 0xf)
        after = framing[write_call][0]
        assert block(framing,after,f"""mov %rax,%rdi
mov %rdx,%rsi
call *{classifier}
test %rax,%rax
jne {retry:x}
test %rdx,%rdx
je {fail:x}""")==wire+progress
        block(framing,wire+progress,f"add %rdx,{index}\ncmp ${width:#x},{index}\njb {wire+loop_pc:x}")
    reset = "%ebp" if early else "%r12d"
    block(framing,wire+0x98,f"xor {reset},{reset}\njmp {wire+body_loop:x}")

    # The offer read follows completion of the challenge body.
    header_read = wire + 0x110
    length_check = wire + (0x148 if early else 0x14b)
    body_read = wire + 0x19f
    source = "%r13" if early else "%r15"
    capacity = "0xfd0" if early else "0x780"
    body_ptr = "0x30" if early else "0x10"
    init = wire + (0xe1 if early else 0xe6)
    block(framing,init,f"movl $0x0,{header}(%rsp)\nxor %ebp,%ebp")
    block(framing,wire+(0x17a if early else 0x178),f"xor %r12d,%r12d\njmp {body_read:x}")
    block(connect,auth+(0x11c if early else 0x122),"movq $0x40b0,(%rsp)")
    block(framing,length_check,f"""mov {header}(%rsp),%ebp
bswap %ebp
mov %ebp,%eax
add $0xffffbf4f,%eax
cmp $0xffffbf50,%eax
setb %al
cmp %rbp,{capacity}(%rsp)
setb %cl
or %al,%cl
mov $0x4,%al
jne {wire+(0x820 if early else 0x253):x}""")
    header_call = block(framing,header_read,f"""mov $0x4,%edx
sub %rbp,%rdx
lea (%rsp,%rbp,1),%rsi
add ${header},%rsi
mov {source},%rdi""")
    body_call = block(framing,body_read,f"""mov %rbp,%rdx
sub %r12,%rdx
mov {body_ptr}(%rsp),%rax
lea (%rax,%r12,1),%rsi
mov {source},%rdi""")
    for site,loop_pc,cursor,limit in ((header_call,header_read,"%rbp","$0x4"),(body_call,body_read,"%r12","%rbp")):
        if early:
            block(framing,site,"call *%rbx")
            read = image.slots[referenced(framing[wire+0xee],"mov","%rbx")]
        else:
            read = indirect_target(image,framing[site])
        assert "9TcpStream" in image.names[read] and image.names[read].endswith("4Read4read")
        retry = loop_pc-(16 if site==header_call else 15)
        fail = wire+(0x81e if site==header_call else 0x842) if early else wire+0x251
        block(framing,framing[site][0],f"""mov %rax,%rdi
mov %rdx,%rsi
call *{classifier}
test %rax,%rax
jne {retry:x}
test %rdx,%rdx
je {fail:x}
add %rdx,{cursor}
cmp {limit},{cursor}
jb {loop_pc:x}""")
        done = length_check if site==header_call else wire+(0x1d2 if early else 0x1d5)
        assert block(framing,retry,f"cmp $0x1,%rax\njne {fail:x}\ncmp {limit},{cursor}\njae {done:x}")==loop_pc


    check_offer_gate(image, wire, framing, early)


def check_offer_gate(image, wire, framing, early):
    if early:
        block(framing,wire+0x1f5,"mov 0x30(%rsp),%rsi\nmov %rbp,%rdx")
        call = wire+0x1fd
        routine = framing
        failure = wire+0x812
        result = f"mov 0x230(%rsp),%r12\ntest %r12,%r12\nje {failure:x}"
    else:
        site = block(framing,wire+0x205,"mov 0x10(%rsp),%r8\nmov %rbp,%r9")
        approval = int(framing[site][1].split()[1],16)
        assert "6client7approveI" in image.names[approval]
        routine = instructions(image.path,image.names[approval],"t")
        call = block(routine,approval+0x25,"mov %r8,%rsi\nmov %r9,%rdx")
        result = f"mov 0x210(%rsp),%rbp\ntest %rbp,%rbp\nje {approval+0x64d:x}"
    decoder = indirect_target(image,routine[call])
    assert image.names[decoder].endswith("5offer6decode")
    block(routine,routine[call][0],result)
    code = instructions(image.path,image.names[decoder],"T")
    reject = decoder+0x54
    block(code,decoder,f"""mov %rdi,%rax
lea -0x40b1(%rdx),%rcx
cmp $0xffffffffffffbffe,%rcx
jbe {reject:x}
cmpb $0x5a,(%rsi)
jne {reject:x}
cmpb $0x54,0x1(%rsi)
jne {reject:x}
cmpb $0x4f,0x2(%rsi)
jne {reject:x}
cmpb $0x31,0x3(%rsi)
jne {reject:x}
mov 0xac(%rsi),%ecx
bswap %ecx
lea 0xb0(%rcx),%rdi
add $0xffffbfff,%ecx
cmp $0xffffc000,%ecx
setae %cl
cmp %rdi,%rdx
sete %dil
test %dil,%cl
jne {decoder+0x5c:x}
movq $0x0,(%rax)
ret
push %rax
movups 0x4(%rsi),%xmm0""")

    base = wire if early else approval
    cap_site = base+(0x37e if early else 0x1b5)
    req, resp = ("%rbx","%r14") if early else ("%r14","%r15")
    fail = base+(0x812 if early else 0x64d)
    block(routine,cap_site,f"""lea -0x1({req}),%eax
cmp $0xf000,%eax
setb %al
lea -0x1({resp}),%ecx
cmp $0xf000,%ecx
setb %cl
test %cl,%al
je {fail:x}""")
    config_site = base+(0x3ae if early else 0x1ec)
    config = indirect_target(image,routine[config_site])
    assert image.names[config].endswith("8preimage13configuration")
    config_code = instructions(image.path,image.names[config],"T")
    domain = b"confined-tee/config/hidden-v3\0one-request\0no-resume\0no-early-data\0"
    suite = b"Noise_NK_25519_ChaChaPoly_SHA256"
    block(config_code,config,"mov %esi,%ecx\nmov %rdi,%rax")
    for offset, part, dest, load in (
            (5,domain[48:64],"0x30(%rdi)","movups"),(16,domain[32:48],"0x20(%rdi)","movups"),
            (27,domain[16:32],"0x10(%rdi)","movups"),(38,domain[:16],"(%rdi)","movups"),
            (76,suite[:16],"0x42(%rax)","movaps"),(87,suite[16:],"0x52(%rax)","movaps")):
        end, asm = config_code[config+offset]
        match = re.fullmatch(load+r" (-?0x[0-9a-f]+)\(%rip\),%xmm0",asm)
        assert match and image.data(".rodata",end+int(match[1],16),16)==part
        block(config_code,end,f"movups %xmm0,{dest}")
    block(config_code,config+48,"""movw $0x61,0x40(%rdi)
shr $0x10,%esi
mov %ecx,%edi
shr $0x18,%edi
mov %edx,%r8d
shr $0x10,%r8d
mov %edx,%r9d
shr $0x18,%r9d""")
    block(config_code,config+98,"""mov %dil,0x62(%rax)
mov %sil,0x63(%rax)
mov %ch,0x64(%rax)
mov %cl,0x65(%rax)
mov %r9b,0x66(%rax)
mov %r8b,0x67(%rax)
mov %dh,0x68(%rax)
mov %dl,0x69(%rax)
ret""")
    hash_site = block(routine,routine[config_site][0],
                      ("lea 0x10(%rsp),%rdi" if early else "mov %rsp,%rdi")+
                      "\nmov $0x6a,%edx\nmov %r13,%rsi")
    assert image.names[indirect_target(image,routine[hash_site])].endswith("9Initiator6sha256")
    pc = routine[hash_site][0]
    for i in range(32):
        got = i+(16 if early else 0)
        expected = i+(0xe0 if early else 0xb8)
        src = f"{got:#x}(%rsp)" if got else "(%rsp)"
        pc = block(routine,pc,f"movzbl {src},%eax\ncmp {expected:#x}(%rsp),%al\njne {fail:x}")

    # Hash the deployment fields, then the nonce/key/deployment binding, before
    # entering evidence verification. The early build retains the SHA slot in rbx.
    if early:
        dep_call = block(routine,pc,"""mov %r14,0x40(%rsp)
mov %rbx,0x30(%rsp)
lea 0x80(%rsp),%rsi
mov %rbp,%r14
lea 0xe58(%rsp),%rbp
mov %rbp,%rdi""")
        end, asm = routine[routine[dep_call][0]]
        slot = re.fullmatch(r"mov (0x[0-9a-f]+)\(%rip\),%rbx",asm)
        assert slot and image.slots[end+int(slot[1],16)]==indirect_target(image,routine[hash_site])
        bind_call = block(routine,end,"""lea 0x510(%rsp),%r13
mov $0x9f,%edx
mov %r13,%rdi
mov %rbp,%rsi
call *%rbx
lea 0xef7(%rsp),%rbp
mov %rbp,%rdi
mov %r15,%rsi
lea 0x60(%rsp),%rdx
mov %rdx,%r15
mov %r13,%rcx""")
        verify_call = block(routine,routine[bind_call][0],"""lea 0x170(%rsp),%rdi
mov $0xa1,%edx
mov %rbp,%rsi
call *%rbx
lea 0x230(%rsp),%rdi
mov 0x48(%rsp),%rsi
mov %r12,%rdx
mov %r14,%rcx""")
    else:
        dep_call = block(routine,pc,"lea 0x58(%rsp),%rsi\nlea 0x6f8(%rsp),%r13\nmov %r13,%rdi")
        hash1 = block(routine,routine[dep_call][0],"lea 0x4ce(%rsp),%rdi\nmov $0x9f,%edx\nmov %r13,%rsi")
        bind_call = block(routine,routine[hash1][0],"""lea 0x797(%rsp),%r13
mov %r13,%rdi
mov 0xe0(%rsp),%rsi
lea 0x38(%rsp),%rdx
lea 0x4ce(%rsp),%rcx""")
        hash2 = block(routine,routine[bind_call][0],"lea 0x150(%rsp),%rdi\nmov $0xa1,%edx\nmov %r13,%rsi")
        assert all(indirect_target(image,routine[h])==indirect_target(image,routine[hash_site]) for h in (hash1,hash2))
        verify_call = block(routine,routine[hash2][0],"""lea 0x210(%rsp),%rdi
mov 0x20(%rsp),%rsi
mov %rbp,%rdx
mov %r12,%rcx""")
    for site, suffix in ((dep_call,"8preimage10deployment"),(bind_call,"8preimage7binding")):
        assert image.names[indirect_target(image,routine[site])].endswith(suffix)
    assert "15verify_evidence" in image.names[int(routine[verify_call][1].split()[1],16)]
    claims_slot = 0x230 if early else 0x210
    block(routine,routine[verify_call][0],f"cmpq $0xffffffffffffffff,{claims_slot:#x}(%rsp)\nje {fail:x}")


def check_file_progress(loop):
    b = min(loop)
    assert block(loop,b,"push %rbp\npush %r15\npush %r14\npush %r13\npush %r12\npush %rbx\nsub $0x18,%rsp")==b+0xe
    block(loop,b+0xe,f"test %rdx,%rdx\nje {b+0xf7:x}\nmov %rdx,%rbx\nmov %rsi,%r14\nmov %rdi,%r15")
    block(loop,b+0x60,f"""test %rbx,%rbx
je {b+0xf7:x}
mov %r15,%rdi
mov %r14,%rsi
mov %rbx,%rdx
call *%r13
cmp $0x1,%rax
jne {b+0xa0:x}""")
    block(loop,b+0xa0,f"""test %rdx,%rdx
je {b+0x10b:x}
mov %rbx,%rax
sub %rdx,%rax
jb {b+0x114:x}
add %rdx,%r14
mov %rax,%rbx
jmp {b+0x60:x}""")
    block(loop,b+0xf7,"xor %edx,%edx\nmov %rdx,%rax\nadd $0x18,%rsp\npop %rbx\npop %r12\npop %r13\npop %r14\npop %r15\npop %rbp\nret")


def check_linux_read_cursor(image, exact):
    check_linux_file_cursor(image, exact, writing=False)


def check_linux_file_cursor(image, exact, *, writing):
    from check_decode_writer import rip_address
    from check_uniform_qualification import routine
    loop = instructions(image.path,image.names[exact],"t")
    assert min(loop)==exact
    check_file_progress(loop)
    b = exact
    operation = "write" if writing else "read"
    file = routine(image,"std2fsNtB5_4File","5Write5write" if writing else "4Read4read",kind="T")
    w = min(file)
    assert image.slots[rip_address(loop[b+0x20],"mov","r13")] == w
    jump = rip_address(loop[b+0x27],"lea","r12")
    block(loop,b+0x2e,f"jmp {b+0x69:x}")
    block(file,w,"push %rbp\nmov %rsp,%rbp\npush %r14\npush %rbx\nmov (%rdi),%edi")
    assert image.names[indirect_target(image,file[w+9])] in (operation,"__libc_" + operation)
    block(file,w+0xf,f"mov %rax,%rbx\nmov %rax,%rdx\ncmp $0xffffffffffffffff,%rax\njne {w+0x42:x}")
    assert image.names[indirect_target(image,file[w+0x1b])] == "__errno_location"
    from check_dispatch_send import check_file_abi
    check_file_abi(image.path,indirect_target(image,file[w+9]),writing,indirect_target(image,file[w+0x1b]))
    block(file,w+0x21,"movslq (%rax),%rdx")
    functions = rip_address(file[w+0x24],"mov","rax")
    block(file,w+0x2b,"mov (%rax),%rax")
    table = rip_address(file[w+0x2e],"lea","rcx")
    block(file,w+0x35,f"cmp %rcx,%rax\njne {w+0x50:x}\nshl $0x20,%rdx\nor $0x2,%rdx")
    block(file,w+0x42,"xor %eax,%eax\ncmp $0xffffffffffffffff,%rbx\nsete %al\npop %rbx\npop %r14\npop %rbp\nret")
    # The first OS error can also install the Linux callbacks. The errno
    # survives that call and rejoins the same tag-2 return path.
    assert rip_address(file[w+0x50],"lea","rdi") == table
    block(file,w+0x57,"mov %rdx,%r14")
    install = routine(image,"os_functions13set_functions19set_functions_inner",kind="T")
    assert indirect_target(image,file[w+0x5a]) == min(install)
    assert rip_address(install[min(install)],"mov","rax") == functions
    block(install,min(install)+7,"mov %rdi,(%rax)\nret")
    block(file,w+0x60,f"mov %r14,%rdx\njmp {w+0x3a:x}")
    # Linux's OS error has tag 2. Its table entry chooses the EINTR test.
    block(loop,b+0x7b,"mov %edx,%eax\nand $0x3,%eax\nmovslq (%r12,%rax,4),%rax\nadd %r12,%rax\njmp *%rax")
    assert jump+struct.unpack("<i",image.data(".rodata",jump+8,4))[0] == b+0x30
    block(loop,b+0x30,"mov %r13,%r12\nmov %rdx,%r13\nshr $0x20,%r13\nmov %rdx,%rbp")
    getter = routine(image,"os_functions16get_os_functions",kind="T")
    assert indirect_target(image,loop[b+0x3d]) == min(getter)
    assert rip_address(getter[min(getter)],"mov","rax") == functions
    block(getter,min(getter)+7,"mov (%rax),%rax\nret")
    block(loop,b+0x43,"mov %r13d,%edi\nmov %r12,%r13")
    assert rip_address(loop[b+0x49],"lea","r12")==jump
    block(loop,b+0x50,f"call *0x10(%rax)\nmov %rbp,%rdx\ntest %al,%al\nje {b+0xf9:x}")
    assert loop[b+0x5e][0]==b+0x60 and loop[b+0x5e][1] in ("xchg %ax,%ax","nop")
    classify = image.slots[table+16]
    assert "4unix14is_interrupted" in image.names[classify]
    block(instructions(image.path,image.names[classify],"t"),classify,"cmp $0x4,%edi\nsete %al\nret")
    assert rip_address(loop[b+0x10b],"lea","rdx") != 0
    block(loop,b+0x112,f"jmp {b+0xf9:x}")
    assert image.names[indirect_target(image,loop[b+0x124])].endswith("16slice_index_fail")
    for offset, bad in ((0xa8,"add %rdx,%rax"),(0xad,"sub %rdx,%r14"),(0x6f,"mov %r14,%rdx")):
        changed = loop.copy()
        changed[b+offset] = loop[b+offset][0],bad
        try:
            check_file_progress(changed)
        except ValueError:
            continue
        raise AssertionError("accepted a changed file transfer cursor")


def check_reader(path):
    image = Image(path, PRELOADED_CLIENT)
    def body(fragment, *others, exact_suffix=False):
        matches = [(pc,name) for pc,name in image.names.items() if fragment in name and all(part in name for part in others)]
        if exact_suffix:
            matches = [(pc,name) for pc,name in matches if name.endswith(fragment)]
        (start,name), = matches
        return start, instructions(path,name,"t")

    check_entry_cutoff(image,body)
    reader, code = body("14read_preloaded")
    exact, loop = body("18default_read_exactNtNtCsh0g7Hz38UNf_3std2fs4File")
    block(code,reader+0x28,f"""mov %rsp,%rsi
mov $0x41,%edx
mov %rax,%rdi
call {exact:x}
test %rax,%rax
jne {reader+0x5f:x}
movzbl (%rsp),%r14d
cmp $0x40,%r14
jbe {reader+0x7a:x}""")
    block(loop,exact+0xa0,f"""test %rdx,%rdx
je {exact+0x10b:x}
mov %rbx,%rax
sub %rdx,%rax
jb {exact+0x114:x}
add %rdx,%r14
mov %rax,%rbx
jmp {exact+0x60:x}""")
    block(loop,exact+0x69,"mov %r15,%rdi\nmov %r14,%rsi\nmov %rbx,%rdx\ncall *%r13")
    block(code,reader+0x80,"mov $0x88,%edi\nmov $0x1,%esi")
    assert image.names[indirect_target(image,code[reader+0x8a])].endswith("19___rust_alloc_zeroed")
    block(code,reader+0x95,"""movups 0x1(%rsp),%xmm0
movups 0x11(%rsp),%xmm1
movups 0x21(%rsp),%xmm2
movups 0x31(%rsp),%xmm3
movups %xmm3,0x41(%rax)
movups %xmm2,0x31(%rax)
movups %xmm1,0x21(%rax)
movups %xmm0,0x11(%rax)
mov %rax,(%rbx)
mov %r14,0x8(%rbx)""")

    main, entry = body("12nitro_client4main",exact_suffix=True)
    auth, _ = body("13connect_nitroNtNtNt")
    check_handshake_io(image, auth, None, early=False)
    block(entry,main+0x442,f"""call {auth:x}
movzbl 0x1b3(%rsp),%r12d
mov 0x90(%rsp),%r13
cmp $0x2,%r12b
je {main+0x3f4:x}""")
    fail = main+0x59c
    assert image.names[indirect_target(image,entry[fail])].endswith("18handle_alloc_error")
    from check_stack_notification import release_wait
    wait = release_wait(image,body)
    arm,_ = body("14RequestRelease20after_authentication")
    block(entry,main+0x4a7,f"""lea 0x90(%rsp),%rdi
call {arm:x}
cmpl $0x1,0x90(%rsp)
jne {main+0x4e3:x}""")
    for role, site, offset in (("15genuine_request",0x588,0xb3),("13cover_request",0x6ae,0x135)):
        start, caller = body("12nitro_client"+role,exact_suffix=True)
        block(entry,main+site,f"call {start:x}")
        dominates(entry,main+site,(main+0x45c,main+0x45e),(fail,))
        block(caller,start+offset,f"call {reader:x}")
        dominates(entry,main+site,(main+0x4bc,main+0x4e3),(fail,))
        # LLVM merges preparation-error exits. Require a successful wait
        # along every ordinary route into the checkpoint coordinator.
        if role=="15genuine_request":
            sites = ((0x1a7,0x1b4,0x1b6),(0x202,0x20f,0x1b6),(0x354,0x361,0x36e))
            checkpoint = start+0x3a9
            callee = "18genuine_checkpoint7request"
        else:
            sites = ((0xa6,0xb3,0x320),(0x30d,0x31a,0x320),(0x41e,0x42b,0x438))
            checkpoint = start+0x723
            callee = "17client_checkpoint3run"
        assert callee in image.names[int(caller[checkpoint][1].split()[1],16)]
        edges = []
        for call,branch,success in sites:
            end = block(caller,start+call,f"lea 0x30(%rsp),%rdi\ncall {wait:x}\ntest %rax,%rax")
            assert end==start+branch
            nxt,op = caller[end]
            if op.startswith("jne "):
                assert nxt==start+success
            else:
                assert op==f"je {start+success:x}"
            dominates(caller,end,(start+call,caller[start+call][0]))
            edges.append((end,start+success))
        dominates_any(caller,checkpoint,edges)
        if role=="13cover_request":
            cue = start+0x15a
            target = int(caller[cue][1].split()[1],16)
            assert "5Write9write_all" in image.names[target]
            block(caller,start+0x13a,f"mov 0x40(%rsp),%rbp\ntest %rbp,%rbp\nje {start+0x198:x}")
            dominates(caller,cue,(start+offset,caller[start+offset][0]))
            dominates(caller,cue,(start+0x142,start+0x144))
    from check_public_notification import check_single_send
    start,_ = body("19public_notification10dispatcher5start",exact_suffix=True)
    for caller in ("6scoped5scopeNCINvNtCsfVNazKy7dJv_12nitro_client17client_checkpoint3run",
                   "_RINvNtCsfVNazKy7dJv_12nitro_client18genuine_checkpoint3run"):
        _, code = body(caller)
        assert sum(op==f"call {start:x}" for _,op in code.values())==1
    thunk, callback = body("begin_short_backtraceNCNvNtNtCsfVNazKy7dJv_12nitro_client19public_notification")
    entry, dispatch = body("Dispatcher8dispatch",exact_suffix=True)
    timer,_ = body("19public_notification7timerfdNtB2_5Armed4wait",exact_suffix=True)
    block(callback,thunk+0x420,f"""cmp $0x1,%eax
jne {thunk+0x442:x}
test %r15,(%rsp,%r14,8)
je {thunk+0x442:x}
mov 0x18(%rbx),%esi
mov (%rbx),%rdi
mov 0x8(%rbx),%rdx
call {entry:x}""")
    send = block(dispatch,entry,f"""push %r15
push %r14
push %rbx
sub $0x10,%rsp
mov %rdx,%r14
mov %rdi,%r15
mov %esi,0xc(%rsp)
lea 0xc(%rsp),%rdi
call {timer:x}
mov %rax,%rbx
test %rax,%rax
jne {entry+0xb0:x}
mov (%r15),%rcx
mov $0x3,%al
xchg %al,(%rcx)
cmp $0x2,%al
jae {entry+0x5f:x}
mov %al,0xb(%rsp)
mov (%r14),%edi
lea 0xb(%rsp),%rsi
mov $0x1,%edx
mov $0x4040,%ecx""")
    check_single_send(image,entry,dispatch,send,(0x23,0x29),(0x32,0x34))
    print("Both post-authentication roles call the same fixed 65-byte reader.")


def request_by_stop(trace, cutoff):
    # Equality with the cutoff belongs to the disclosure opportunity.
    second = trace.get("second_forwarded_ns")
    request = trace.get("request_forwarded_ns")
    if second is None or request is None:
        return False
    return (second <= request <= second + 2_000_000_000 and request < cutoff
            and request <= trace.get("public_eof_ns",request))


def stopped_request_controls():
    second = 100
    limit = second + 2_000_000_000
    trace = dict(second_forwarded_ns=second,request_forwarded_ns=limit)
    assert request_by_stop(trace,limit+1)
    assert not request_by_stop(trace,limit)
    assert not request_by_stop(dict(trace,request_forwarded_ns=limit+1),limit+2)
    assert not request_by_stop(dict(trace,public_eof_ns=limit-1),limit+1)
    assert not request_by_stop({"second_forwarded_ns":second},limit+1)
    assert not request_by_stop({},limit+1)


def check_stopped_request(folder, report, cutoff, expected):
    # Only use the collector's already observed forwarding and EOF events.
    trace = json.loads((folder/"transport.json").read_bytes())
    start = trace["second_forwarded_ns"]
    limit = start + 2_000_000_000
    assert report["start_ns"] <= start < limit < cutoff
    request = trace.get("request_forwarded_ns")
    eof = trace["public_eof_ns"]
    reached = request_by_stop(trace,cutoff)
    assert reached == expected
    if not expected:
        assert request is None and start <= eof <= limit
    print(f"{folder.name}: {'request' if reached else 'EOF'} "
          f"{(request if reached else eof)-start} ns after second handshake forwarding")


def replay_missed_cutoff(folder, verifier, role, prompt, pin=PRELOADED_CLIENT):
    from addressed_reference import digest
    from capture_mailbox_transport import check_completed_retirement
    from development_profiles import SEPARATE_DEADLINES_POLICY
    from public_grant import stopped_offer
    from replay_session import VERIFIER

    def load(name):
        return json.loads((folder/name).read_bytes())

    owner = load("owner.json")
    launch = load("result.json")
    trace = load("transport.json")
    policy = folder/"policy.json"
    assert digest(policy)==SEPARATE_DEADLINES_POLICY and digest(verifier)==VERIFIER
    assert launch["passed"] and not launch["remaining_enclaves"]
    assert launch["initial_small_hugepages"]==launch["final_small_hugepages"]
    assert owner["client_sha256"]==pin and owner["trusted_role"]==role
    assert launch["input_hex"]==owner["input_hex"]==prompt.encode().hex()
    skipped = pin==EARLY_CUTOFF_CLIENT and role=="cover"
    assert owner["pipe_input_bytes"]==len(prompt.encode())
    assert owner["pipe_suffix_bytes"]==(len(prompt.encode()) if skipped else 0)
    assert owner["answer"] is None and owner["notification"] is None and owner["client_exit"]==1
    offer, frames = stopped_offer(folder,verifier,policy,launch,before_request=True)
    assert (offer["max_request_bytes"],offer["max_response_bytes"])==(1052,16)
    assert {k for k in trace if k.endswith("_forwarded_ns")}=={name+"_forwarded_ns" for name in frames}
    assert all(owner[k]==v for k,v in trace.items())
    reserved = load("shadow.json") if role=="genuine" else owner
    check_completed_retirement(trace,supervisor=reserved,require_confirmation=True)
    assert "public_grant" not in reserved and "record_seen_ns" not in reserved
    if skipped:
        assert all(k not in owner for k in ("prompt_accepted","prompt_query_ns","request_cue_ns"))
    elif role=="cover":
        assert owner["prompt_accepted"] is True and "request_cue_ns" not in owner
    cutoff = owner["deadline_ns"]
    earliest = trace["first_forwarded_ns"]+1_000_000_000
    assert cutoff==owner["start_ns"]+1_000_000_000
    assert owner["start_ns"] <= trace["first_forwarded_ns"] <= trace["second_forwarded_ns"]
    assert cutoff<=earliest<=trace["public_eof_ns"]
    print(f"{folder.name}: earliest permitted entry {earliest-cutoff} ns after cutoff")


def replay_accepted(root, stem, verifier, pin):
    from public_grant import collector_response_floor
    cover, genuine = (root/f"{stem}-accepted-{role}-fixture" for role in ("cover","genuine"))
    accepted_pair(cover,genuine,verifier,pin=pin,require_receiver=True)
    check_pair(cover,genuine,pin)
    for folder, file in ((cover,"owner.json"),(genuine,"summary.json")):
        def load(name):
            return json.loads((folder/name).read_bytes())
        placement, pending, report = load("placement.json"), load("blocking-receive.json"), load(file)
        check_client_stdio(placement)
        check_blocking_reader(pending,placement)
        check_public_clock_sample(load("public-clock.json"),placement,pending,report,
                                  load("public-launch.json") if (folder/"public-launch.json").exists() else None)
        assert pending["end_ns"] <= report["deadline_ns"]
        check_stopped_request(folder,report,report["deadline_ns"],True)
        trace = load("transport.json")
        floor = collector_response_floor(load("relay-grant.json"),trace["request_forwarded_ns"])
        assert floor is not None and floor <= trace["response_forwarded_ns"]
        if report["notification"] == "01":
            assert floor < report["deadline_ns"]



def replay(verifier):
    root = Path(__file__).resolve().parent
    replay_accepted(root,"preloaded-input",verifier,PRELOADED_CLIENT)
    from check_prompt_reader import reserved_pair
    for kind in ("malformed","overflow"):
        cover, genuine = (root/f"preloaded-input-{kind}-{role}-fixture" for role in ("cover","genuine"))
        reserved_pair(cover,genuine,verifier,shared=True,require_confirmation=True,
                      malformed=kind=="malformed",shared_pin=PRELOADED_CLIENT)
        for folder in (cover,genuine):
            report = json.loads((folder/"owner.json").read_bytes())
            cutoff = report["start_ns"] + 210_000_000_000
            assert report.get("deadline_ns",cutoff) == cutoff
            check_stopped_request(folder,report,cutoff,False)

    for key,prompt in (("ascii","hello"),("utf8","Привет!")):
        for role in ("cover","genuine"):
            replay_missed_cutoff(root/f"preloaded-input-cutoff-{key}-{role}-fixture",verifier,role,prompt)


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    parser.add_argument("--replay",type=Path,metavar="OFFER_VERIFIER")
    args = parser.parse_args()
    writer_controls()
    stopped_request_controls()
    check_reader(args.client)
    if args.replay:
        replay(args.replay)
