"""Check the genuine post-decode result ABI for the allocation-free withheld profile."""
import re
import struct

from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_decode_writer import rip_address
from check_timed_poll import dominates
from check_rounds import FAMILIES
from check_uniform_qualification import routine
from check_wipe import block


CLIENT = "9e7ad3b8444071c2f5feb73322087ebe5fd9a678851c94e0aa1962330ec7fead"


def error_table(image, body, pc, name):
    address = rip_address(body[pc],"lea","rdx")
    # Box<dyn Error> = data pointer + vtable. A ZST needs no allocation or
    # deallocation. Its drop glue is null, size zero and required alignment one.
    if struct.unpack("<3Q",image.data(".data.rel.ro",address,24)) != (0,0,1):
        raise ValueError("expected a zero-sized checkpoint error")
    if any(address+i in image.slots for i in (0,8,16)):
        raise ValueError("relocated error layout")
    for slot, method in ((24,"5Debug3fmt"),(32,"7Display3fmt")):
        symbol = image.names[image.slots[address+slot]]
        if name not in symbol or not symbol.endswith(method):
            raise ValueError("wrong checkpoint result vtable")
    return address


def return_path(image, body, pc):
    b = min(body)
    end = block(body,pc,f"""mov %rax,%rbx
mov $0x1,%eax
test %ebp,%ebp
je {b+0x102:x}
test %r14b,%r14b
je {b+0x1a0:x}""")
    string = rip_address(body[end],"lea","rdi")
    assert image.data(".rodata",string,18) == b"V3 channel failure"
    block(body,body[end][0],"mov $0x12,%esi")
    assert image.names[indirect_target(image,body[b+0xfa])].endswith("convert4FromReE4from")
    block(body,b+0x100,f"jmp {b+0x109:x}")

    withheld = error_table(image,body,b+0x102,"12NoCheckpoint")
    noreply = error_table(image,body,b+0x1a4,"7NoReply")
    assert withheld != noreply
    block(body,b+0x1a0,f"test %dl,%dl\nje {b+0x1b0:x}")
    block(body,b+0x1ab,f"jmp {b+0x109:x}")
    block(body,b+0x1b0,f"cmp $0x101,%rbx\njae {b+0x285:x}")
    assert image.names[indirect_target(image,body[b+0x1bd])].endswith("5stdio6stdout")
    for edge in ((0xd3,0xd9),(0xe3,0xe5),(0xe8,0x1a0),(0x1a2,0x1b0),(0x1b7,0x1bd)):
        dominates(body,b+0x1bd,(b+edge[0],b+edge[1]))
    # Once readiness is zero the only instructions are the static vtable
    # selection and these exact shared wipes; RAX=1 and RDX=vtable survive.
    end = block(body,body[b+0x102][0],f"""xor %ecx,%ecx
nopl 0x0(%rax,%rax,1)
movb $0x0,0x40(%rsp,%rcx,1)
movb $0x0,0x41(%rsp,%rcx,1)
movb $0x0,0x42(%rsp,%rcx,1)
movb $0x0,0x43(%rsp,%rcx,1)
add $0x4,%rcx
cmp $0x100,%rcx
jne {b+0x110:x}
movl $0x0,0x20(%rsp)
movl $0x0,0x24(%rsp)""")
    for index in range(16):
        address = (f"{index:#x}" if index else "")+"(%rsp)"
        end = block(body,end,"movb $0x0,"+address)
    block(body,end,"add $0x140,%rsp\npop %rbx\npop %r12\npop %r14\npop %r15\npop %rbp\nret")



def propagate(body, start, stop, data, vtable):
    """Follow the two-word result across cleanup branches and normal SysV calls."""
    b = min(body)
    pending = [(b+start, (("rax","data"),("rdx","vtable")))]
    seen = set()
    reached = False
    def key(arg):
        if arg.startswith("%"):
            return FAMILIES.get(arg[1:])
        return arg if arg == "0x20(%rsp)" else None

    while pending:
        pc,tags = pending.pop()
        if (pc,tags) in seen:
            continue
        seen.add((pc,tags))
        state = dict(tags)
        if pc == b+stop:
            if state.get(data) != "data" or state.get(vtable) != "vtable":
                raise ValueError("changed checkpoint result during cleanup")
            reached = True
            continue
        end,asm = body[pc]
        op,_,operands = asm.partition(" ")
        args = re.split(r",(?![^()]*\))",operands)
        dst = key(args[-1])
        successors = [end]
        if op.startswith("j"):
            successors = [int(operands,16)] if op == "jmp" else [end,int(operands,16)]
        elif op == "call":
            for reg in ("rax","rcx","rdx","rsi","rdi","r8","r9","r10","r11"):
                state.pop(reg,None)
        elif op == "mov":
            value = state.get(key(args[0]))
            if dst is not None:
                if value is not None and (args[-1] == "%"+dst or args[-1] == dst):
                    state[dst] = value
                else:
                    state.pop(dst,None)
        elif "nop" in asm or op in ("cmp","test"):
            pass
        elif op in ("movb","movq","and","xor","add","sub","dec","inc","pop","lea","shl","sete"):
            state.pop(dst,None)
        else:
            raise ValueError("unclassified result cleanup instruction "+asm)
        pending.extend((edge,tuple(sorted(state.items()))) for edge in successors)
    assert reached


def drop_zero_sized(body):
    # The static error tables above have no destructor and size zero. Both
    # zero tests must bypass their indirect call/tail-call on the true edges.
    b = min(body)
    block(body,b,f"""push %r14
push %rbx
push %rax
mov %rsi,%r14
mov %rdi,%rbx
mov (%rsi),%rax
test %rax,%rax
je {b+0x17:x}""")
    block(body,b+0x17,f"mov 0x8(%r14),%rsi\ntest %rsi,%rsi\nje {b+0x34:x}")
    block(body,b+0x34,"add $0x8,%rsp\npop %rbx\npop %r14\nret")

def check_decision(image, body, pc):
    return_path(image,body,pc)
    b = min(body)
    # Preserve the heap-error/non-answer distinction and the public failure
    # status. Change exactly one emitted instruction at a time.
    for off, replacement in ((0xdc,"xor %eax,%eax"),(0xe3,f"je {b+0x1a4:x}"),
                             (0x102,body[b+0x1a4][1]),(0x110,"call *%rax")):
        changed = dict(body)
        if off == 0x102:
            # RIP-relative LEA to the actual NoReply vtable at this new PC.
            dest = rip_address(body[b+0x1a4],"lea","rdx")
            replacement = f"lea {dest-body[b+off][0]:#x}(%rip),%rdx"
        changed[b+off] = body[b+off][0], replacement
        try:
            return_path(image,changed,pc)
        except ValueError:
            continue
        raise AssertionError("accepted corrupted checkpoint result")

    display = routine(image,"12NoCheckpoint","7Display3fmt")
    start = min(display)
    block(display,start,"mov %rsi,%rdi")
    text = b"no addressed record at checkpoint"
    label = rip_address(display[start+3],"lea","rsi")
    assert image.data(".rodata",label,len(text)) == text
    block(display,start+10,f"mov ${len(text):#x},%edx")
    end,op = display[start+15]
    displacement, = re.fullmatch(r"jmp \*(-?0x[0-9a-f]+)\(%rip\)",op).groups()
    name = image.names[image.slots[end+int(displacement,16)]]
    assert "Formatter" in name and "write_str" in name
    check_error_exit(image)


def check_error_exit(image):
    main_name, = (name for name in image.names.values() if name.endswith("12nitro_client4main"))
    main = routine(image,main_name)
    m = min(main)
    genuine_body = routine(image,"12nitro_client15genuine_request")
    genuine = min(genuine_body)
    propagate(genuine_body,0x42d,0x347,"rax","rdx")
    propagate(main,0x5f2,0x103,"r12","0x20(%rsp)")
    corrupted = genuine_body.copy()
    corrupted[genuine+0x58d] = corrupted[genuine+0x58d][0],"mov %r14,%rdx"
    try:
        propagate(corrupted,0x42d,0x347,"rax","rdx")
    except ValueError as exc:
        if str(exc) != "changed checkpoint result during cleanup":
            raise
    else:
        raise AssertionError("accepted damaged deferred result vtable")
    block(main,m+0x5ed,f"call {genuine:x}\nmov %rax,%r12\nmov %rdx,0x20(%rsp)\njmp {m+0x643:x}")
    block(main,m+0x103,f"test %r12,%r12\njne {m+0x723:x}")
    block(main,m+0x723,"mov %r12,%rdi\nmov 0x20(%rsp),%rsi")
    target = int(main[m+0x72b][1].removeprefix("call "),16)
    drop = instructions(image.path,image.names[target],"t")
    assert "drop_glue" in image.names[target] and "Result" in image.names[target]
    drop_zero_sized(drop)
    changed = drop.copy()
    changed[target+0x1e] = changed[target+0x1e][0],f"jne {target+0x34:x}"
    try:
        drop_zero_sized(changed)
    except ValueError:
        pass
    else:
        raise AssertionError("accepted deallocation of zero-sized checkpoint error")
    message = b"nitro-client: request failed\n"
    address = rip_address(main[m+0x730],"lea","rdi")
    assert image.data(".rodata",address,len(message)) == message
    block(main,m+0x737,f"mov ${2*len(message)+1:#x},%esi")
    assert image.names[indirect_target(image,main[m+0x73c])].endswith("5stdio7__eprint")
    block(main,m+0x742,"mov $0x1,%edi")
    assert image.names[indirect_target(image,main[m+0x747])].endswith("7process4exit")
