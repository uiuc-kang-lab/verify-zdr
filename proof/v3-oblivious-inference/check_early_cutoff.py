"""Audit the common pre-preparation deadline branch and replay its Nitro controls."""
import argparse
import json
import re
from pathlib import Path

from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_notification_receiver import check_report_capture
from check_preloaded_input import check_handshake_io, check_clock, replay_accepted, replay_missed_cutoff
from check_public_notification import check_image
from check_stack_notification import release_wait
from check_timed_poll import dominates
from check_wipe import block
from compare_response_decoder import Image
from placed_notification_capture import check_reader_ownership
from trusted_mailbox_epoch import EARLY_CUTOFF_CLIENT


def check_entry(image, *, uniform_publication=False, uniform_qualification=False, uniform_exchange=False, uniform_decode=False, framed=False):
    cover_call = 0x70a if uniform_decode and not framed else 0x6e4 if uniform_publication else 0x705
    saved_register = "r14" if uniform_publication else "r15"
    path = image.path
    def routine(suffix):
        if framed:
            suffix = suffix.replace("12nitro_client", "19nitro_framed_client")
        (pc,name), = [(a,n) for a,n in image.names.items() if n.endswith(suffix)]
        return pc,instructions(path,name,"t")

    wait = release_wait(image,routine)
    arm,_ = routine("14RequestRelease20after_authentication")
    gate,code = routine("14RequestRelease18check_entry_window")
    main,entry = routine("12nitro_client4main")
    def string_at(body,pc,value):
        end,asm = body[pc]
        assert asm.startswith("lea ") and "(%rip)" in asm
        offset = int(asm.split()[1].split("(")[0],16)
        assert image.data(".rodata",end+offset,len(value))==value

    if uniform_decode and not framed:
        string_at(code,gate+0xb,b"V3_CHECKPOINT_MONOTONIC_NS")
        string_at(code,gate+0x1a9,b"checkpoint already passed")
        block(code,gate+8,"mov %rdi,%rbx")
        block(code,gate+0x9b,f"""mov %r14,%rax
shr $0x9,%rax
movabs $0x44b82fa09b5a53,%rcx
mul %rcx
shr $0xb,%rdx
mov (%rbx),%rax
cmp %rdx,%rax
jne {gate+0x13f:x}
imul $0x3b9aca00,%rdx,%rax
sub %rax,%r14
cmp %r14,0x8(%rbx)
jge {gate+0x141:x}
xor %eax,%eax
jmp {gate+0x14e:x}""")
        block(code,gate+0x13f,f"""jl {gate+0xcf:x}
mov %rbx,%rdi
call {wait:x}
test %rax,%rax
je {gate+0x1a9:x}
add $0x20,%rsp
pop %rbx
pop %r14
pop %rbp
ret""")
        block(code,gate+0x1b0,f"jmp {gate+0x83:x}")
        tail = block(code,gate+0x83,"mov $0x19,%edx\nmov $0x2a,%edi\nadd $0x20,%rsp\npop %rbx\npop %r14\npop %rbp")
        end,op = code[tail]
        assert op.startswith("jmp *") and op.endswith("(%rip)")
        slot = end+int(op[5:].split("(")[0],16)
        assert "5Error3new" in image.names[image.slots[slot]]
    else:
        string_at(code,gate+0xa,b"V3_CHECKPOINT_MONOTONIC_NS")
        string_at(code,gate+0x1b8,b"checkpoint already passed")
        tail = block(code,gate+0x8a,"mov $0x19,%edx\nmov $0x2a,%edi\nmov %rbx,%rsi\nadd $0x28,%rsp\npop %rbx\npop %r14")
        end,op = code[tail]
        assert op.startswith("jmp *") and op.endswith("(%rip)")
        slot = end+int(op[5:].split("(")[0],16)
        assert "5Error3new" in image.names[image.slots[slot]]
        block(code,gate+0x167,f"""mov %rax,%rcx
shr $0x9,%rax
movabs $0x44b82fa09b5a53,%rdx
mul %rdx
shr $0xb,%rdx
mov (%rbx),%rax
cmp %rdx,%rax
jne {gate+0x1a1:x}
imul $0x3b9aca00,%rdx,%rax
sub %rax,%rcx
cmp %rcx,0x8(%rbx)
jge {gate+0x1a3:x}
xor %eax,%eax
add $0x28,%rsp
pop %rbx
pop %r14
ret
jl {gate+0x197:x}
mov %rbx,%rdi
call {wait:x}
test %rax,%rax
je {gate+0x1b8:x}
add $0x28,%rsp
pop %rbx
pop %r14
ret""")
        block(code,gate+7,"mov %rdi,%rbx")
        block(code,gate+0x1bf,f"jmp {gate+0x8a:x}")
    env_call = 0x8a5 if uniform_exchange else 0x896 if uniform_qualification else 0x571
    for instruction in (code[gate+(0x1a if uniform_decode and not framed else 0x1b)],entry[main+env_call]):
        assert image.names[indirect_target(image,instruction)].endswith("3env3var5inner")
    if uniform_qualification or uniform_exchange:
        from check_qualification_selector import role_entries
        return role_entries(image, routine, string_at, main, entry, arm, gate, uniform_exchange=uniform_exchange)
    block(entry,main+0x4ca,f"""lea 0x90(%rsp),%rdi
call {arm:x}
cmpl $0x1,0x90(%rsp)
jne {main+0x4f0:x}""")
    block(entry,main+0x4f0,f"""mov 0x98(%rsp),%r12
mov 0xa0(%rsp),%rax
mov %r12,0x60(%rsp)
mov %rax,0x20(%rsp)
mov %rax,0x68(%rsp)
lea 0x60(%rsp),%rdi
call {gate:x}
mov %rax,%r13
test %rax,%rax
mov 0x28(%rsp),%{saved_register}
je {main+0x558:x}""")
    string_at(entry,main+0x560,b"V3_TRUSTED_CLIENT_ROLE")
    noreturn = main+0x552
    assert image.names[indirect_target(image,entry[noreturn])].endswith("18handle_alloc_error")
    auth_call = main+0x44e
    auth_pc = int(entry[auth_call][1].split()[1],16)
    assert "13connect_nitro" in image.names[auth_pc]
    block(entry,auth_call,f"""call {auth_pc:x}
movzbl 0x1b3(%rsp),%r12d
mov 0x90(%rsp),%r13
cmp $0x2,%r12b
jne {main+0x481:x}""")
    dominates(entry,main+0x4d2,(main+0x468,main+0x481),(noreturn,))
    for suffix,site in (("15genuine_request",0x5ed),("13cover_request",cover_call)):
        target,_ = routine("12nitro_client"+suffix)
        block(entry,main+site,f"call {target:x}")
    for site in (0x558,0x571,0x5ed,cover_call):
        dominates(entry,main+site,(main+0x4df,main+0x4f0),(noreturn,))
        dominates(entry,main+site,(main+0x524,main+0x558),(noreturn,))
    return routine, string_at, auth_pc, entry[main+0x42d]


def check(path):
    image = Image(path, EARLY_CUTOFF_CLIENT)
    routine, string_at, auth, resolver = check_entry(image)
    check_handshake_io(image, auth, resolver, early=True)
    check_image(image,placed=True,indirect_slot=True)
    clock,sample_body = routine("19public_notification12monotonic_ns")
    check_clock(image,clock,sample_body)
    for module,sample,clock_error,compare,expired,dispatch in (
            ("17client_checkpoint",0x228,0x232,0x23c,0x27a,0x265),
            ("18genuine_checkpoint",0x242,0x250,0x25a,0x298,0x286)):
        def checkpoint(symbol):
            prefix = rf"_RINvNtCs[0-9A-Za-z]+_12nitro_client{module}{symbol}Nt"
            (pc,name), = [(a,n) for a,n in image.names.items() if re.match(prefix,n)]
            return pc,instructions(path,name,"t")
        request,body = checkpoint("7request")
        run,_ = checkpoint("3run")
        sample_use = ("mov %rdx,%r15\ntest $0x1,%al" if module=="17client_checkpoint"
                      else "mov %rax,%rcx\nmov %rdx,%rax\ntest $0x1,%cl")
        assert block(body,request+sample,f"call {clock:x}\n{sample_use}")==request+clock_error
        assert body[request+clock_error][1].startswith("jne ")
        deadline_cmp = ("mov 0x8(%rsp),%rax\ncmp %r15,%rax" if module=="17client_checkpoint"
                        else "mov 0x8(%rsp),%rcx\ncmp %rax,%rcx")
        assert block(body,body[request+clock_error][0],deadline_cmp)==request+compare
        block(body,request+compare,f"jbe {request+expired:x}")
        string_at(body,request+expired,b"checkpoint already passed")
        block(body,request+dispatch,f"call {run:x}")
        for guard in (clock_error,compare):
            pc = request+guard
            dominates(body,request+dispatch,(pc,body[pc][0]))
    print("The armed public wait target gates the role lookup and both role entries.")


if __name__=="__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    parser.add_argument("--replay",type=Path,metavar="OFFER_VERIFIER")
    args=parser.parse_args()
    check(args.client)
    if args.replay:
        root=Path(__file__).resolve().parent
        replay_accepted(root,"early-cutoff",args.replay,EARLY_CUTOFF_CLIENT)
        replay_accepted(root,"public-launch",args.replay,EARLY_CUTOFF_CLIENT)
        for role in ("cover","genuine"):
            folder = root/f"public-launch-accepted-{role}-fixture"
            assert (folder/"public-launch.json").is_file()
            assert json.loads((folder/"public-clock.json").read_bytes())["clock_source"]=="public-launch"
        for stem in ("receiver-owner","fixed-report"):
            replay_accepted(root,stem,args.replay,EARLY_CUTOFF_CLIENT)
            for role in ("cover","genuine"):
                folder = root/f"{stem}-accepted-{role}-fixture"
                clock = json.loads((folder/"public-clock.json").read_bytes())
                check_reader_ownership(clock)
                assert clock["receiver_setup"]=="reader-bind"
                if stem=="fixed-report":
                    check_report_capture(folder)
        for key,prompt in (("ascii","hello"),("utf8","Привет!")):
            for role in ("genuine","cover"):
                replay_missed_cutoff(root/f"early-cutoff-{key}-{role}-fixture",args.replay,
                                     role,prompt,EARLY_CUTOFF_CLIENT)
