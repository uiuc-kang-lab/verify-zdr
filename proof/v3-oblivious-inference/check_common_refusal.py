"""Check the single post-decode release gate, shared refusal return and output cursor."""
import re

from genuine_writer_cost import DATA_WRITE_COSTS
from check_allocation_free_withheld import check_error_exit, error_table
from check_bpe_tables_native import indirect_target
from check_decode_writer import check_duplicate, check_sink
from check_cache import instructions
from check_sqrt import output
from check_dispatch_send import check_kernel_args, check_cancel_returns
from check_uniform_exchange_publication import reject_mutation
from check_uniform_qualification import routine
from check_wipe import block

CLIENT = "f90d59415dbf708b414327be4fc9525518c43737c7fae92719c725267bfd3c97"


def check_gate(image, body, writer):
    b = min(body)
    copy = min(routine(image,"8Response15copy_fixed_bodyKj10_"))
    select = min(routine(image,"14uniform_decode13select_record"))
    pc = block(body,b,f"""push %rbp
push %r15
push %r14
push %rbx
sub $0x128,%rsp
mov %esi,%ebp
mov %rdi,%r14
mov %ebp,%r15d
xor $0x1,%r15b
xorps %xmm0,%xmm0
movaps %xmm0,(%rsp)
mov %rsp,%rbx
mov %rbx,%rsi
call {copy:x}
movzbl 0x20(%r14),%r14d
test %r14b,%r14b
sete %cl
and %bpl,%al
and %cl,%al
movzbl %al,%esi
mov %rbx,%rdi
call {select:x}
movq $0x0,0x18(%rsp)
xorps %xmm0,%xmm0""")
    for offset in range(0x110,0x1f,-16):
        pc = block(body,pc,f"movaps %xmm0,{offset:#x}(%rsp)")
    pc = block(body,pc,"lea 0x18(%rsp),%rsi\nlea 0x20(%rsp),%rdx\nmov $0x100,%ecx\nmov %rbx,%rdi")
    assert image.names[indirect_target(image,body[pc])].endswith("7v3_wire19decode_for_delivery")
    # DL=0 denotes Answer, R14B=0 denotes Complete and R15B holds !ready.
    block(body,body[pc][0],f"""or %r14b,%dl
setne %cl
or %r15b,%cl
jne {b+0x133:x}
cmp $0x101,%rax
jae {b+0x1de:x}
movzbl %r14b,%edi
lea 0x20(%rsp),%rsi
mov %rax,%rdx
call {min(writer):x}""")
    pc = block(body,b+0x133,"mov $0x1,%eax")
    error_table(image,body,pc,"7NoReply")
    block(body,body[pc][0],f"jmp {b+0x143:x}")
    pc = block(body,b+0x143,"xor %ecx,%ecx\ndata16 cs nopw 0x0(%rax,%rax,1)")
    for offset in range(0x20,0x24):
        pc = block(body,pc,f"movb $0x0,{offset:#x}(%rsp,%rcx,1)")
    pc = block(body,pc,f"add $0x4,%rcx\ncmp $0x100,%rcx\njne {b+0x150:x}\nmovl $0x0,0x18(%rsp)\nmovl $0x0,0x1c(%rsp)")
    for i in range(16):
        pc = block(body,pc,"movb $0x0,"+(f"{i:#x}" if i else "")+"(%rsp)")
    block(body,pc,"add $0x128,%rsp\npop %rbx\npop %r14\npop %r15\npop %rbp\nret")


def instruction_counts(image, finish, decoder_steps):
    # check_gate, check_body and check_selection have established these
    # ranges, call edges and ordinary outcomes. The body copy falls through
    # its allocation-length guard for every well-formed Response.
    b = min(finish)
    copy = routine(image,"8Response15copy_fixed_bodyKj10_")
    select = routine(image,"14uniform_decode13select_record")
    copy_ret = min(pc for pc,(_,op) in copy.items() if op=="ret")
    select_ret, = (pc for pc,(_,op) in select.items() if op=="ret")
    caller = sum(pc < b+0xd8 for pc in finish)
    prefix = caller + sum(pc<=copy_ret for pc in copy) + sum(pc<=select_ret for pc in select) + decoder_steps
    # Count the checked blocks dynamically. The wipe visits offsets 0..255
    # in groups of four before the fixed record, token and epilogue stores.
    visits = ((0xd8,0xe1,1), (0x133,0x13f,1), (0x143,0x145,1),
              (0x150,0x16f,64), (0x171,0x1dd,1))
    count = sum(times * sum(b+lo<=pc<=b+hi for pc in finish) for lo,hi,times in visits)
    if count != 481:
        raise ValueError("different post-decode refusal instruction count")

    gate = sum(b+0xd8<=pc<=b+0xe1 for pc in finish)
    return prefix+gate, prefix+count


def check_writer(image, writer, sink, clone):
    w = min(writer)
    block(writer,w,f"test %dil,%dil\nje {w+0x1c:x}")
    pc = block(writer,w+0x1c,"push %r15\npush %r14\npush %r13\npush %r12\npush %rbx\nsub $0x20,%rsp\nmov %rdx,%rbx\nmov %rsi,%r14")
    assert image.names[indirect_target(image,writer[pc])].endswith("5stdio6stdout")
    pc = block(writer,writer[pc][0],"movl $0x1,0xc(%rsp)\nlea 0x10(%rsp),%rdi\nlea 0xc(%rsp),%rsi")
    assert indirect_target(image,writer[pc]) == min(clone)
    block(writer,writer[pc][0],f"""cmpb $0x0,0x10(%rsp)
je {w+0x5b:x}
mov 0x18(%rsp),%r15
jmp {w+0xbc:x}
mov 0x14(%rsp),%eax
mov %eax,0x8(%rsp)
test %rbx,%rbx
je {w+0xaf:x}
lea 0x8(%rsp),%r12
movabs $0x1700000003,%r15
xor %r13d,%r13d
jmp {w+0x8b:x}""")
    # RBX is the bounded length, R14 is the first decoded byte, R13 is
    # the sent count. EINTR retries without advancing any of those registers.
    pc = block(writer,w+0x80,f"""cmp $0x1,%rax
jne {w+0xcd:x}
cmp %rbx,%r13
jae {w+0xaf:x}
mov %rbx,%rdx
sub %r13,%rdx
lea (%r14,%r13,1),%rsi
mov %r12,%rdi
call {min(sink):x}
test %rax,%rax
jne {w+0x80:x}
test %rdx,%rdx
je {w+0xb2:x}
add %rdx,%r13
cmp %rbx,%r13
jb {w+0x8b:x}
xor %r15d,%r15d
mov 0x8(%rsp),%edi""")
    assert image.names[indirect_target(image,writer[pc])] == "__libc_close"
    block(writer,writer[pc][0],"mov %r15,%rax\nadd $0x20,%rsp\npop %rbx\npop %r12\npop %r13\npop %r14\npop %r15\nret")
    block(writer,w+0xcd,f"mov %rdx,%r15\njmp {w+0xb2:x}")


def check_writer_costs(writer):
    # Entry and return are included. Calls count as one at this boundary.
    # Each visit ends at the last instruction before the named successor.
    b = min(writer)
    def span(lo, end):
        return sum(b+lo<=pc<b+end for pc in writer)
    opened = span(0,0x5) + span(0x1c,0x54)
    returned = span(0xbc,0xcd)
    closed = span(0xb2,0xbc) + returned
    ready = opened + span(0x5b,0x68)
    loop = ready + span(0x68,0x7c)
    success = span(0xaf,0xb2) + closed
    # Every positive short write returns directly to the same cursor block.
    # On EINTR the intact cursor is still strictly below the length.
    positive = span(0x8b,0xaf)
    retry = span(0x8b,0xa2) + span(0x80,0x8b)
    zero = span(0x8b,0xa7)
    error = span(0x8b,0xa2) + span(0x80,0x86) + span(0xcd,0xd2)
    costs = (opened + span(0x54,0x5b) + returned, ready + success, loop + success,
             positive, retry, loop + zero + closed, loop + error + closed)
    if costs != (27,32,36,12,11,44,46):
        raise ValueError(f"changed release writer instruction costs {costs}")


def successful_write_costs(image,sink,file):
    # A normal in-range byte count takes the same Rust and libc return
    # branches for every length. The libc entry predicates are thread state.
    binary=image.path
    write=instructions(binary,"__libc_write","t")
    cancel=instructions(binary,"__syscall_cancel","t")
    internal=instructions(binary,"__internal_syscall_cancel","t")
    arch=instructions(binary,"__syscall_cancel_arch","t")
    w,c,n=map(min,(write,cancel,internal))
    assert indirect_target(image,file[min(file)+9])==w
    block(write,w,f"""sub $0x10,%rsp
movslq %edi,%rdi
xor %r9d,%r9d
xor %r8d,%r8d
push $0x1
xor %ecx,%ecx
call {c:x}
add $0x18,%rsp
ret""")
    block(cancel,c,f"""sub $0x10,%rsp
push 0x18(%rsp)
call {n:x}
pop %rdx
pop %rcx
cmp $0xfffffffffffff000,%rax
ja {c+0x20:x}
add $0x8,%rsp
ret""")
    regs = dict(rdi="fd",rsi="cursor",rdx="remaining",rbx="saved register")
    check_kernel_args(binary,"__libc_write",w,regs,{},(1,"fd","cursor","remaining",0,0,0))
    check_cancel_returns(binary)
    # Resolve each direct-route decision and its alternative. All ordinary
    # exits from the architecture helper return to the checked result test.
    pc = block(internal,n,"push %rbx\nmov %rcx,%r10\nmov %fs:0x10,%rbx\nmov 0x308(%rbx),%eax")
    end,op = internal[pc]
    relative, = re.fullmatch(r"cmpb \$0x0,(-?0x[0-9a-f]+)\(%rip\)",op).groups()
    flag = end+int(relative,16)
    if re.search(rf"^0*{flag:x} [bBdD] __libc_single_threaded$",output("nm",binary),re.M) is None:
        raise ValueError("different libc single-thread flag")
    block(internal,n+0x1a,f"""jne {n+0x60:x}
test $0x1,%al
jne {n+0x60:x}
test $0x10,%al
jne {n+0x60:x}""")
    def span(code,lo,end):
        base=min(code)
        return sum(base+lo<=pc<base+end for pc in code)
    rust = (span(sink,0,0x18)+span(sink,0x42,0x47)+span(sink,0x68,0x6c)+span(sink,0xdd,0xe7)
            +span(file,0,0x1b)+span(file,0x42,0x50))
    common = rust+len(write)+span(cancel,0,0x1c)
    direct = [common+span(internal,0,last)+span(internal,0x60,0x69) for last in (0x1c,0x20,0x24)]
    checked = common+span(internal,0,0x58)+len(arch)
    if tuple(direct + [checked]) != DATA_WRITE_COSTS:
        raise ValueError(f"different in-range data-write costs {direct}, {checked}")


def check(image, finish):
    writer = routine(image,"12nitro_client16release_response")
    sink = routine(image,"ClientOutput","stdout4Sink5writeB4_")
    file = routine(image,"std2fsNtB5_4File","5Write5write",kind="T")
    clone = routine(image,"BorrowedFd18try_clone_to_owned",kind="T")
    check_gate(image,finish,writer)
    check_writer(image,writer,sink,clone)
    check_writer_costs(writer)
    check_duplicate(image,clone)
    check_sink(image,sink,file)
    successful_write_costs(image,sink,file)
    check_error_exit(image)
    for old,new in (("and %bpl,%al","or %bpl,%al"),("or %r14b,%dl","and %r14b,%dl"),
                    ("or %r15b,%cl","and %r15b,%cl"),("cmp $0x100,%rcx","cmp $0x80,%rcx")):
        reject_mutation(finish,old,new,lambda changed: check_gate(image,changed,writer))
    for old,new in (("sub %r13,%rdx","add %r13,%rdx"),("add %rdx,%r13","inc %r13")):
        reject_mutation(writer,old,new,lambda changed: check_writer(image,changed,sink,clone))
