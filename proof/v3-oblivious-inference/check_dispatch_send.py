"""Follow arguments through the pinned x86-64 libc cancellation wrappers to Linux."""
import re

from check_cache import instructions
from check_wipe import block


def check_send_abi(binary, send_target):
    regs = dict(rdi="fd", rsi="sample pointer", rdx=1, rcx=0x4040, rbx="saved register")
    check_kernel_args(binary, "__send", send_target, regs, {}, (44,"fd","sample pointer",1,0x4040,0,0))


def check_kernel_args(binary, entry, target, regs, stack, expected, *, entry_kind="t"):
    routines = {entry, "__syscall_cancel", "__internal_syscall_cancel", "__syscall_cancel_arch"}
    code = {}
    entries = {}
    for name in routines:
        body = instructions(binary, name, entry_kind if name==entry else "t")
        entries[name] = min(body)
        code.update(body)
    if target != entries[entry]:
        raise ValueError("different libc wrapper entry")
    cancel = min(instructions(binary, "__syscall_do_cancel", "t"))
    # Offset zero holds the caller's return address. Positive stack offsets
    # may supply additional SysV arguments.
    pending = [(target, regs, 0, stack, frozenset())]
    reached = set()
    while pending:
        pc, regs, sp, stack, path = pending.pop()
        if pc in path:
            raise ValueError("unexpected loop before kernel syscall")
        path = path | {pc}
        end, asm = code[pc]
        op, _, args = asm.partition(" ")
        if op == "syscall":
            actual = tuple(regs.get(r) for r in ("rax","rdi","rsi","rdx","r10","r8","r9"))
            if actual != expected:
                raise ValueError("different kernel syscall arguments")
            reached.add(pc)
            continue
        if op == "jne":
            dst = int(args, 16)
            if dst == cancel:
                if pc != entries["__syscall_cancel_arch"] + 5:
                    raise ValueError("unexpected syscall cancellation edge")
            else:
                pending.append((dst, regs.copy(), sp, stack.copy(), path))
        elif op == "call":
            dst = int(args, 16)
            if dst not in entries.values():
                raise ValueError("unexpected callee before kernel syscall")
            sp -= 8
            stack[sp] = "return address"
            end = dst
        elif op == "sub" and args == "$0x10,%rsp":
            sp -= 16
        elif op == "push":
            if args.startswith("$"):
                value = int(args[1:], 16)
            elif args.startswith("%"):
                value = regs[args[1:]]
            elif args == "0x18(%rsp)":
                value = stack[sp+24]
            else:
                raise ValueError("unknown syscall stack operand")
            sp -= 8
            stack[sp] = value
        elif op == "movslq" and args in ("%ecx,%rcx", "%edi,%rdi"):
            # Both supplied integers are already sign-extended (a valid socket
            # fd and the constant flags). The pointer stays full-width.
            reg = args.split(",")[1][1:]
            value = regs.get(reg)
            if value != "fd" and not (isinstance(value, int) and 0 <= value < 2**31):
                raise ValueError("unverified sign extension in libc wrapper")
        elif asm in ("xor %ecx,%ecx","xor %edx,%edx","xor %esi,%esi"):
            regs["r"+args.split(",")[0][2:]] = 0
        elif op == "xor" and args in ("%r8d,%r8d", "%r9d,%r9d"):
            regs[args.split(",")[0][1:-1]] = 0
        elif asm in ("mov %fs:0x10,%rbx","lea 0x308(%rbx),%r11"):
            regs[args.split(",")[1][1:]] = "thread state"
        elif asm in ("mov 0x308(%rbx),%eax","mov (%rdi),%eax"):
            regs["rax"] = "cancellation state"
        elif asm == "mov %r11,0x8(%rsp)":
            if sp+16 > 0:
                raise ValueError("syscall wrapper writes into the caller frame")
            stack[sp+8] = regs["r11"]
        elif op == "mov" and (m := re.fullmatch(r"0x([0-9a-f]+)\(%rsp\),%(r\w+)",args)):
            regs[m[2]] = stack[sp+int(m[1],16)]
        elif op == "mov" and (m := re.fullmatch(r"%(r\w+),%(r\w+)",args)):
            regs[m[2]] = regs[m[1]]
        elif op in ("test","testb","cmpb"):
            pass  # Both branch outcomes are explored.
        else:
            raise ValueError(f"unclassified instruction before kernel syscall: {asm}")
        pending.append((end, regs, sp, stack, path))
    if reached != {entries["__internal_syscall_cancel"]+0x65, entries["__syscall_cancel_arch"]+0x2c}:
        raise ValueError("different set of kernel syscall sites")


def check_cancel_returns(binary):
    internal = instructions(binary,"__internal_syscall_cancel","t")
    c = min(internal)
    arch = instructions(binary,"__syscall_cancel_arch","t")
    a = min(arch)
    block(arch,a+0x2c,"syscall\nret")
    block(internal,c+0x65,"syscall\npop %rbx\nret")
    block(internal,c+0x43,f"""call {a:x}
mov 0x308(%rbx),%edx
pop %rcx
pop %rsi
cmp $0xfffffffffffffffc,%rax
je {c+0x70:x}
pop %rbx
ret""")
    cancel = min(instructions(binary,"__syscall_do_cancel","t"))
    block(internal,c+0x70,f"and $0x39,%edx\ncmp $0x8,%edx\njne {c+0x56:x}\ncall {cancel:x}")


def check_file_abi(binary, libc_target, writing, errno_location):
    number = int(writing)
    name = "__libc_write" if writing else "__libc_read"
    regs = dict(rdi="fd",rsi="cursor",rdx="remaining",rbx="saved register")
    check_kernel_args(binary,name,libc_target,regs,{},(number,"fd","cursor","remaining",0,0,0))
    wrapper = instructions(binary,name,"t")
    b = min(wrapper)
    cancel = instructions(binary,"__syscall_cancel","t")
    c = min(cancel)
    block(wrapper,b+0x11,f"call {c:x}\nadd $0x18,%rsp\nret")
    # The common cancellation code returns the raw kernel value. Linux errors
    # in [-4095,-1] become -1 with positive errno in the thread's TLS slot.
    block(cancel,c+0xd,f"pop %rdx\npop %rcx\ncmp $0xfffffffffffff000,%rax\nja {c+0x20:x}\nadd $0x8,%rsp\nret")
    block(cancel,c+0x20,"mov $0xffffffffffffffc8,%rdx\nneg %eax\nmov %eax,%fs:(%rdx)\nmov $0xffffffffffffffff,%rax\nadd $0x8,%rsp\nret")
    getter = instructions(binary,"__errno_location","t")
    assert min(getter)==errno_location
    block(getter,errno_location,"mov $0xffffffffffffffc8,%rax\nadd %fs:0x0,%rax\nret")
