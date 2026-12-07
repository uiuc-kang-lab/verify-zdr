"""Check both timer enrollments and compare the shared ELF's dispatcher callbacks."""
from check_cache import instructions
from check_public_dispatcher import dispatcher_edges
from check_sqrt import disassemble
from check_timed_poll import dominates
from check_wipe import block
from compare_stack_wipe import canonical


def check(image):
    def body(entry):
        return instructions(image.path, image.names[entry], "t")

    for entry, guard, arg, saved, later, stack, overflow, first, second, arm, scope in (
        (0x5c0cf0, 0x5c0d0a, "%rdi", "%rbx", "%r15", 0x50, 0x5c1071,
         0x5c0d3c, 0x5c0ed1, 0x5bea50, 0x5c0f47),
        (0x5c1490, 0x5c14af, "%rsi", "%r15", "%r12", 0x58, 0x5c17f0,
         0x5c14ec, 0x5c164b, 0x5c29a0, 0x5c16c7),
    ):
        code = body(entry)
        block(code, guard, f"""cmp $0xfffffffffa0a1eff,{arg}
ja {overflow:x}
mov {arg},{saved}
lea 0x5f5e100({arg}),{later}
lea {stack:#x}(%rsp),%rdi
mov {later},%rsi
call {arm:x}
cmpb $0x0,{stack:#x}(%rsp)
je {first:x}""")
        block(code, first, f"""mov {stack+4:#x}(%rsp),%ebp
mov {later},{stack-16:#x}(%rsp)
movq $0x0,{stack-8:#x}(%rsp)
lea {stack:#x}(%rsp),%rdi
mov {saved},%rsi
call {arm:x}
cmpl $0x1,{stack:#x}(%rsp)
jne {second:x}""")
        op, target = code[scope][1].split()
        if op != "call" or "5scope" not in image.names[int(target, 16)]:
            raise ValueError("different scoped thread setup")
        for dest in (first, second):
            branch, = (pc for pc, (_, asm) in code.items()
                       if asm in (f"je {dest:x}", f"jne {dest:x}"))
            dominates(code, scope, (branch, dest))
        timer = body(arm)
        for offset, function in ((0x18, "timerfd_create"), (0x67, "timerfd_settime")):
            end, asm = timer[arm + offset]
            slot = 0x9e8308 if offset == 0x18 else 0x9e8310
            if asm != f"call *{slot-end:#x}(%rip)" or function not in image.names[image.slots[slot]]:
                raise ValueError("different timer enrollment adapter")
        block(timer, arm + 0xe, "mov $0x1,%edi\nmov $0x80000,%esi")
        block(timer, arm + 0x4a, """xorps %xmm0,%xmm0
movaps %xmm0,(%rsp)
mov %rdx,0x10(%rsp)
mov %r14,0x18(%rsp)
mov %rsp,%rdx
mov %ebp,%edi
mov $0x1,%esi
xor %ecx,%ecx""")

    wait = body(0x5beb70)
    block(wait, 0x5beb70, """push %rax
movq $0x0,(%rsp)
mov %rsp,%rsi
mov $0x8,%edx
call 5b47a0
test %rax,%rax
je 5beb8d
pop %rcx
ret
cmpq $0x1,(%rsp)
jne 5beb98
xor %eax,%eax
pop %rcx
ret""")
    if "default_read_exact" not in image.names[0x5b47a0]:
        raise ValueError("different timer read")
    for dispatch in (0x5be820, 0x5bebc0):
        dispatcher_edges(image.path, image.names, image.slots, dispatch)

    # Only these two call targets may differ, and each has its own comparison.
    paired = {image.names[0x5c2ac0]: image.names[0x5beb70],
              image.names[0x5bebc0]: image.names[0x5be820]}
    message = b"unexpected checkpoint expiration count"
    for address in (0xae674, 0xae7ba):
        if image.data(".rodata", address, len(message)) != message:
            raise ValueError("different expiration error text")

    def view(entry):
        start, end, code = disassemble(image.path, image.names[entry], kind_expected="t")
        result = []
        for pc, (nxt, asm) in code.items():
            op, args = canonical(asm, start, end, image.names, image.slots)
            if op == "call":
                args = paired.get(args, args)
            if entry == 0x5c2ac0 and pc == start + 0x28 and (op, args) == ("lea", "data ae7ba,%rsi"):
                args = "data ae674,%rsi"
            result.append((pc-start, nxt-pc, op, args))
        return result

    for cover, genuine in ((0x5beb70, 0x5c2ac0), (0x5be820, 0x5bebc0), (0x5c22e0, 0x5c2890)):
        if view(cover) != view(genuine):
            raise ValueError(f"different dispatcher instructions at {cover:x} and {genuine:x}")
    print("verified shared client timer enrollment and both single-send dispatcher callbacks")
