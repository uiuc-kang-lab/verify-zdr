"""Verify the one linked AF_UNIX release thread and its callers in both V3 roles."""
import argparse
import json
from pathlib import Path

from check_bpe_tables_native import accepted_pair, indirect_target
from check_cache import instructions
from check_notification_receiver import packet_measurements
from check_timed_poll import dominates
from check_wipe import block
from compare_response_decoder import Image
from trusted_mailbox_epoch import PUBLIC_NOTIFICATION_CLIENT, PLACED_NOTIFICATION_CLIENT, ISOLATED_LATCH_CLIENT, STACK_LATCH_CLIENT


def check_image(image, placed=False, isolated=False, stack=False, *, indirect_slot=False):
    path = image.path

    def routine(*fragments):
        (pc, name), = [(a,n) for a,n in image.names.items() if all(f in n for f in fragments)]
        return pc, instructions(path,name,"t")

    start, = [pc for pc,name in image.names.items()
              if name.endswith("19public_notification10dispatcher5start")]
    entry, dispatch = routine("19public_notification","Dispatcher8dispatch")
    timer, _ = routine("19public_notification","5Armed4wait")
    wrapper, thunk = routine("begin_short_backtraceNCNvNtNt","19public_notification10dispatcher5start")
    for role in ("17client_checkpoint3run","18genuine_checkpoint3run"):
        _, code = routine("6scoped5scope",role)
        assert sum(op==f"call {start:x}" for _,op in code.values())==1
    if placed or isolated or stack:
        bind, binding = routine("public_notification","8affinity4bind")
        block(thunk,wrapper,f"""push %rbx
mov %rdi,%rbx
mov 0x10(%rdi),%rdi
call {bind:x}
test %rax,%rax
je {wrapper+0x23:x}""")
        if isolated or stack:
            # The closure dereferences the dispatcher to get its borrowed or boxed slot.
            block(thunk,wrapper+0x23,f"""mov 0x18(%rbx),%esi
mov (%rbx),%rax
mov 0x8(%rbx),%rcx
mov (%rax),%rdi
mov (%rcx),%edx
call {entry:x}
pop %rbx
ret""")
            dispatch_call = wrapper+0x32
        else:
            block(thunk,wrapper+0x23,f"""mov 0x18(%rbx),%esi
mov (%rbx),%rdi
mov 0x8(%rbx),%rdx
call {entry:x}
pop %rbx
ret""")
            dispatch_call = wrapper+0x2d
        dominates(thunk,dispatch_call,(wrapper+0x10,wrapper+0x23))
        assert image.names[indirect_target(image,binding[bind+0x84])] in ("sched_setaffinity","__sched_setaffinity_new")
        assert image.names[indirect_target(image,binding[bind+0xe0])] in ("sched_getaffinity","__sched_getaffinity_new")
        block(binding,bind+0x6d,"or %r14,0x100(%rsp,%rbx,8)\nlea 0x100(%rsp),%rdx\nmov $0x80,%esi\nxor %edi,%edi")
        block(binding,bind+0x8a,f"test %eax,%eax\njne {bind+0xea:x}")
        block(binding,bind+0xd1,"lea 0x80(%rsp),%rdx\nmov $0x80,%esi\nxor %edi,%edi")
        block(binding,bind+0xe6,f"test %eax,%eax\nje {bind+0x120:x}")
        block(binding,bind+0x3fa,f"cmp $0x1,%eax\njne {bind+0x412:x}\ntest %r14,(%rsp,%rbx,8)\nje {bind+0x412:x}\nxor %eax,%eax")
        for src,dst in ((0x8c,0x8e),(0xe8,0x120),(0x3fd,0x3ff),(0x403,0x405)):
            dominates(binding,bind+0x405,(bind+src,bind+dst))
        prologue = "push %r15\npush %r14\npush %rbx\nsub $0x10,%rsp\nmov %rdx,%r14\nmov %rdi,%r15"
        wait_error, empty, slot, fd = 0xaf,0x5e,"r15","mov (%r14),%edi\n"
        before_flags = ""
        wake_edge, value_edge = (0x23,0x29),(0x31,0x33)
    else:
        block(thunk,wrapper,f"""push %rax
mov 0x10(%rdi),%esi
mov (%rdi),%rax
mov 0x8(%rdi),%rcx
mov (%rcx),%edx
mov %rax,%rdi
call {entry:x}
pop %rcx
ret""")
        prologue = "push %rbp\npush %r14\npush %rbx\nsub $0x10,%rsp\nmov %edx,%ebp\nmov %rdi,%r14"
        wait_error, empty, slot, fd = 0xac,0x5b,"r14",""
        before_flags = "mov %ebp,%edi\n"
        wake_edge, value_edge = (0x21,0x27),(0x2f,0x31)
    slot_operand = f"0x8(%{slot})"
    if isolated or stack:
        if stack:
            from check_stack_notification import check
            check(image,routine,start)
        else:
            check_allocation(image, routine)
        prologue = "push %rbp\npush %r14\npush %rbx\nsub $0x10,%rsp\nmov %edx,%ebp\nmov %rdi,%r14"
        wait_error, empty, slot_operand = 0xab,0x5a,"(%r14)"
        fd, before_flags = "", "mov %ebp,%edi\n"
        wake_edge, value_edge = (0x21,0x27),(0x2e,0x30)
    load_slot = ""
    if indirect_slot:
        # This build keeps the borrowed slot pointer in the dispatcher until after the wait.
        assert placed and not (stack or isolated)
        load_slot, slot_operand = "mov (%r15),%rcx\n", "(%rcx)"
        wait_error, empty = 0xb0,0x5f
        wake_edge, value_edge = (0x23,0x29),(0x32,0x34)
    send = block(dispatch,entry,f"""{prologue}
mov %esi,0xc(%rsp)
lea 0xc(%rsp),%rdi
call {timer:x}
mov %rax,%rbx
test %rax,%rax
jne {entry+wait_error:x}
{load_slot}mov $0x3,%al
xchg %al,{slot_operand}
cmp $0x2,%al
jae {entry+empty:x}
mov %al,0xb(%rsp)
{fd}lea 0xb(%rsp),%rsi
mov $0x1,%edx
{before_flags}mov $0x4040,%ecx""")
    check_single_send(image,entry,dispatch,send,wake_edge,value_edge)


def check_single_send(image,entry,dispatch,send,wake_edge,value_edge):
    send_names = ("send","__send","__libc_send")
    assert image.names[indirect_target(image,dispatch[send])] in send_names
    calls = [pc for pc,(_,op) in dispatch.items() if op.startswith("call *")
             and image.names[indirect_target(image,dispatch[pc])] in send_names]
    assert calls == [send]
    assert sum(op.startswith("xchg ") for _,op in dispatch.values()) == 1
    dominates(dispatch,send,tuple(entry+k for k in wake_edge))
    dominates(dispatch,send,tuple(entry+k for k in value_edge))
    for pc, (_,op) in dispatch.items():
        if op.startswith("j"):
            assert int(op.split()[1],16) > min(pc,send)
    print("Both roles call one thread start. Its shared callback waits, consumes the slot once and issues at most one one-byte send.")


def check_allocation(image, routine):
    new, ctor = routine("19public_notification","Dispatcher3new")
    latch, publish = routine("19public_notification","Dispatcher5latch")
    timer, _ = routine("19public_notification","5Armed2at")
    for role,call_site,free_site,owner in (
            ("17client_checkpoint",0x100,0x211,0x10),
            ("18genuine_checkpoint",0x137,0x250,0x18)):
        run, request = routine("_RINvNtCsfVNazKy7dJv_12nitro_client"+role+"3run")
        scope, _ = routine("6scoped5scope",role+"3run")
        assert sum(op == f"call {new:x}" for _,op in request.values()) == 1
        after_scope = block(request,run+call_site,f"call {scope:x}")
        free = block(request,run+free_site,f"""mov {owner:#x}(%rsp),%rdi
mov $0x40,%esi
mov $0x40,%edx""")
        assert image.names[indirect_target(image,request[free])].endswith("___rust_dealloc")
        dominates(request,free,(run+call_site,after_scope))
    _, cover = routine("6scoped5scope","17client_checkpoint3run")
    assert sum(op == f"call {latch:x}" for _,op in cover.values()) == 1
    g, genuine = routine("6scoped5scope","18genuine_checkpoint3run")
    block(genuine,g+0x3b9,f"""cmp %rax,0x8(%r13)
jbe {g+0x42e:x}
mov 0x0(%r13),%rcx
mov $0x2,%al
lock cmpxchg %bl,(%rcx)
jne {g+0x42e:x}""")
    dominates(genuine,g+0x3c5,(g+0x3bd,g+0x3bf))
    block(ctor,new+0x22,"mov $0x40,%edi\nmov $0x40,%esi")
    alloc = indirect_target(image,ctor[new+0x2c])
    assert image.names[alloc].endswith("___rust_alloc")
    system, body = routine("11___rdl_alloc")
    block(instructions(image.path,image.names[alloc],"T"),alloc,f"jmp {system:x}")
    # For size and alignment 64 the small-alignment malloc branch is untaken.
    block(body,system,f"""mov %rdi,%rdx
cmp $0x11,%rsi
setb %al
cmp %rdi,%rsi
setbe %cl
test %cl,%al
je {system+0x1d:x}""")
    block(body,system+0x1d,"""push %rbp
mov %rsp,%rbp
sub $0x10,%rsp
movq $0x0,-0x8(%rbp)
cmp $0x9,%rsi
mov $0x8,%eax
cmovae %rsi,%rax
lea -0x8(%rbp),%rdi
mov %rax,%rsi""")
    assert image.names[indirect_target(image,body[system+0x41])] in ("__posix_memalign","posix_memalign")
    block(body,system+0x47,f"""test %eax,%eax
jne {system+0x55:x}
mov -0x8(%rbp),%rax
add $0x10,%rsp
pop %rbp
ret
xor %eax,%eax
add $0x10,%rsp
pop %rbp
ret""")
    block(ctor,new+0x32,f"""test %rax,%rax
je {new+0xbd:x}
mov %rax,%r15
add $0x5f5e100,%r14
movb $0x2,(%rax)
mov %rsp,%rdi
mov %r14,%rsi
call {timer:x}""")
    # Allocation failure reaches the Rust allocation-error handler before
    # timer setup. Timer setup failure drops this exact allocation.
    alloc_error = block(ctor,new+0xbd,"mov $0x40,%edi\nmov $0x40,%esi")
    assert image.names[indirect_target(image,ctor[alloc_error])].endswith("18handle_alloc_error")
    drop = block(ctor,new+0x59,"""mov 0x8(%rsp),%rax
mov %rax,0x8(%rbx)
movq $0x0,(%rbx)
mov $0x40,%esi
mov $0x40,%edx
mov %r15,%rdi""")
    assert image.names[indirect_target(image,ctor[drop])].endswith("___rust_dealloc")
    dominates(ctor,drop,(new+0x57,new+0x59))
    block(ctor,new+0x7e,"mov 0x4(%rsp),%eax\nmov %r15,(%rbx)\nmov %r14,0x8(%rbx)")
    for edge in ((0x13,0x19),(0x35,0x3b),(0x57,0x7e)):
        dominates(ctor,new+0x82,(new+edge[0],new+edge[1]))
    block(publish,latch+0x85,f"""cmp %rax,0x8(%r14)
jbe {latch+0xd:x}
mov (%r14),%rcx
mov $0x2,%al
lock cmpxchg %bl,(%rcx)
jne {latch+0xd:x}""")
    assert publish[latch+0x25][1].startswith("jmp *")
    end, jump = publish[latch+0x25]
    assert "5Error3new" in image.names[image.slots[end + int(jump.split("*")[1].split("(")[0],16)]]
    for edge in ((0xb,0x2b),(0x47,0x78),(0x89,0x8b)):
        dominates(publish,latch+0x90,(latch+edge[0],latch+edge[1]),(latch+0x25,))
    print("Both roles construct one 64-byte, 64-aligned readiness allocation and publish at offset zero.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("client",type=Path)
    parser.add_argument("--encoder",type=Path,help="also replay bounded request preparation with the enrolled canonical helper")
    parser.add_argument("--replay",type=Path,metavar="OFFER_VERIFIER")
    profile = parser.add_mutually_exclusive_group()
    profile.add_argument("--placed",action="store_true")
    profile.add_argument("--isolated-latch",action="store_true")
    profile.add_argument("--stack-latch",action="store_true")
    profile.add_argument("--blocking-receiver",action="store_true",
                         help="check the stack-latch client with the single blocking receive fixtures")
    profile.add_argument("--receiver-clock",action="store_true",
                         help="replay the blocking receive with the cutoff fixed before private setup")
    profile.add_argument("--matched-stdio",action="store_true",
                         help="check the receiver-clock epochs with common client descriptor types")
    args = parser.parse_args()
    if args.matched_stdio:
        args.receiver_clock = True
    if args.receiver_clock:
        args.blocking_receiver = True
    if args.blocking_receiver:
        args.stack_latch = True
    pin = PLACED_NOTIFICATION_CLIENT if args.placed else PUBLIC_NOTIFICATION_CLIENT
    if args.isolated_latch:
        pin = ISOLATED_LATCH_CLIENT
    if args.stack_latch:
        pin = STACK_LATCH_CLIENT
    check_image(Image(args.client,pin),args.placed,args.isolated_latch,args.stack_latch)
    if args.encoder:
        from check_record_request_native import check
        from trusted_mailbox_epoch import CANONICAL_ENCODER
        if check(args.client,pin) != check(args.encoder,CANONICAL_ENCODER):
            raise ValueError("different bounded request instruction counts")
    if args.replay:
        root = Path(__file__).resolve().parent
        stem = "placed-notification" if args.placed else "public-notification"
        if args.isolated_latch:
            stem = "isolated-latch"
        if args.stack_latch:
            stem = "stack-latch"
        if args.blocking_receiver:
            stem = "blocking-receiver"
        if args.receiver_clock:
            stem = "receiver-clock"
        if args.matched_stdio:
            stem = "matched-stdio"
        cover = root/f"{stem}-accepted-cover-fixture"
        genuine = root/f"{stem}-accepted-genuine-fixture"
        accepted_pair(cover,genuine,args.replay,pin=pin,require_receiver=True)
        if args.placed or args.isolated_latch or args.stack_latch:
            from placed_notification_capture import check_pair
            check_pair(cover,genuine,pin)
        if args.isolated_latch or args.stack_latch:
            from check_notification_cache import check_epochs
            check_epochs(json.loads((root/"placed-notification-cache.json").read_bytes()),stem)
            print("Both epoch placements match the reported 64-byte coherence line geometry.")
        for role,folder in (("genuine",genuine),("cover",cover)):
            if args.blocking_receiver:
                from placed_notification_capture import check_blocking_reader
                row = json.loads((folder/"blocking-receive.json").read_bytes())
                placement = json.loads((folder/"placement.json").read_bytes())
                check_blocking_reader(row,placement)
                if args.matched_stdio:
                    from placed_notification_capture import check_client_stdio
                    check_client_stdio(placement)
                report = json.loads((folder/("summary.json" if role=="genuine" else "owner.json")).read_bytes())
                if args.receiver_clock:
                    from check_trusted_mailbox_epoch import check_capture_clock
                    from placed_notification_capture import check_public_clock_sample
                    check_capture_clock(report,True)
                    sample = json.loads((folder/"public-clock.json").read_bytes())
                    launch = folder/"public-launch.json"
                    check_public_clock_sample(sample,placement,row,report,
                                              json.loads(launch.read_bytes()) if launch.exists() else None)
                    trace = json.loads((folder/"transport.json").read_bytes())
                    # The serial collector samples first before forwarding second.
                    # request is sampled after forwarding the admitted application frame.
                    lower = trace["first_forwarded_ns"] + 1_000_000_000
                    upper = min(trace["request_forwarded_ns"],report["deadline_ns"]-1)
                    if lower>upper:
                        raise ValueError("forwarded request incompatible with entry cutoff and authentication wait")
                    print(f"{role} checkpoint entry between {lower-report['receiver_ready_seen_ns']} "
                          f"and {upper-report['receiver_ready_seen_ns']} ns after public origin")
                if not report["receiver"]["begin_ns"] <= row["begin_ns"] <= row["end_ns"] <= report["deadline_ns"]:
                    raise ValueError("reader sample outside the pending pre-cutoff interval")
            print(role,packet_measurements(folder,role,0))
