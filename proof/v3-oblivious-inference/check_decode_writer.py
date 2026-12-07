"""Connect the uniform decoder's authorized stack slice to the genuine Linux write cursor."""
import re
import struct

from check_bpe_tables_native import indirect_target
from check_client_reply import solve
from check_cache import instructions
from check_pack_bounds import solver_path
from check_table_values import lift, query
from check_token import Lift
from check_uniform_qualification import routine
from check_wipe import block


def write_cursor(finish, shift=0):
    m = Lift()
    b = min(finish) + shift
    for reg, name in (("rsp","frame"),("r12","sent"),("rbx","length"),("r14","descriptor")):
        m.write("%"+reg,m.var(name),64)
    wrote = m.var("wrote")
    m.lines.extend(["(assert (bvule length (_ bv256 64)))","(assert (bvult sent length))",
                    "(assert (bvugt wrote (_ bv0 64)))","(assert (bvule wrote (bvsub length sent)))"])
    lift(m,finish,0x24c+shift,0x252+shift)
    end, asm = finish[b+0x252]
    src,index,scale,dest = re.fullmatch(r"lea \((%\w+),(%\w+),([1248])\),(%\w+)",asm).groups()
    m.write(dest,f"(bvadd {m.read(src,64)} (bvmul {m.read(index,64)} (_ bv{scale} 64)))",64)
    assert end == b+0x256
    lift(m,finish,0x256+shift,0x25d+shift)
    checks = [f"(= {m.read('%rdx',64)} (bvsub length sent))",
              f"(= {m.read('%rsi',64)} (bvadd frame (bvadd (_ bv64 64) sent)))",
              f"(= {m.read('%rdi',64)} descriptor)"]
    # The checked sink returns an in-range positive count, preserving the
    # SysV callee-saved cursor and length. Zero and errors bypass this add.
    m.write("%rdx",wrote,64)
    lift(m,finish,0x26c+shift,0x272+shift)
    next_pos = m.read("%r12",64)
    checks += [f"(= {next_pos} (bvadd sent wrote))",f"(bvugt {next_pos} sent)",
               f"(bvule {next_pos} length)",f"(= {m.flags[1]} (bvult (bvadd sent wrote) length))"]
    return query(m,checks)


def rip_address(instruction, opcode, register):
    end, asm = instruction
    offset, = re.fullmatch(rf"{opcode} (-?0x[0-9a-f]+)\(%rip\),%{register}",asm).groups()
    return end + int(offset,16)


def retry_errno(image, sink, file):
    # Under Rust's Linux OS function table, File::write returns a tagged
    # errno. Resolve its jump-table arm and its Interrupted classification.
    s,w = min(sink),min(file)
    assert image.names[indirect_target(image,file[w+0x1b])] == "__errno_location"
    block(file,w+0x21,"movslq (%rax),%rdx")
    functions = rip_address(file[w+0x24],"mov","rax")
    block(file,w+0x2b,"mov (%rax),%rax")
    table = rip_address(file[w+0x2e],"lea","rcx")
    block(file,w+0x35,f"cmp %rcx,%rax\njne {w+0x50:x}\nshl $0x20,%rdx\nor $0x2,%rdx")
    block(sink,s+0x18,"mov %edx,%r14d\nand $0x3,%r14d")
    jump = rip_address(sink[s+0x1f],"lea","rax")
    block(sink,s+0x26,"movslq (%rax,%r14,4),%rcx\nadd %rax,%rcx\njmp *%rcx")
    assert jump + struct.unpack("<i",image.data(".rodata",jump+8,4))[0] == s+0x6c
    block(sink,s+0x6c,"mov %rdx,%rbx\nshr $0x20,%rbx\nmov %rdx,%r15")
    getter = routine(image,"os_functions16get_os_functions",kind="T")
    assert indirect_target(image,sink[s+0x76]) == min(getter)
    assert rip_address(getter[min(getter)],"mov","rax") == functions
    block(getter,min(getter)+7,"mov (%rax),%rax\nret")
    k = image.slots[table+8]
    classifier_name = image.names[k]
    assert classifier_name.endswith("3std3sys2io5error4unix17decode_error_kind")
    classify = instructions(image.path,classifier_name,"t")
    assert k == min(classify)
    block(classify,k,f"dec %edi\nmov $0x2b,%al\ncmp $0x79,%edi\nja {k+0x16:x}\nmov %edi,%eax")
    kinds = image.data(".rodata",rip_address(classify[k+0xb],"lea","rcx"),122)
    assert [i+1 for i,kind in enumerate(kinds) if kind==0x23] == [4]
    block(classify,k+0x12,"movzbl (%rax,%rcx,1),%eax\nret")
    block(sink,s+0x7c,f"""mov %ebx,%edi
call *0x8(%rax)
mov %r15,%rdx
mov %eax,%ecx
mov $0x2,%eax
cmp $0x23,%cl
je {s+0xb3:x}
jmp {s+0xdd:x}""")
    block(sink,s+0xb3,f"lea -0x2(%r14),%eax\ncmp $0x2,%eax\njb {s+0xd8:x}")
    block(sink,s+0xd8,"mov $0x1,%eax")


def check_duplicate(image, clone):
    """Bind Rust's descriptor result to the Linux F_DUPFD_CLOEXEC call."""
    c = min(clone)
    fcntl = instructions(image.path,"__libc_fcntl64","t")
    f = min(fcntl)
    inner = instructions(image.path,"__fcntl64_nocancel_adjusted","t")
    a = min(inner)
    block(clone,c+7,"mov %rdi,%rbx\nmov (%rsi),%edi\nxor %r14d,%r14d\nmov $0x406,%esi\nmov $0x3,%edx\nxor %eax,%eax")
    assert indirect_target(image,clone[c+0x1b])==f
    # Command 0x406 takes neither locking case nor the F_GETOWN case.
    block(fcntl,f,f"""sub $0x58,%rsp
mov %rdx,0x30(%rsp)
mov %fs:0x28,%rax
mov %rax,0x18(%rsp)
xor %eax,%eax
lea 0x60(%rsp),%rax
movl $0x10,(%rsp)
mov %rax,0x8(%rsp)
lea 0x20(%rsp),%rax
mov %rax,0x10(%rsp)
cmp $0x7,%esi
je {f+0x60:x}
cmp $0x26,%esi
je {f+0x60:x}
call {a:x}
mov 0x18(%rsp),%rdx
sub %fs:0x28,%rdx
jne {f+0x7d:x}
add $0x58,%rsp
ret""")
    block(inner,a,f"""sub $0x18,%rsp
mov %fs:0x28,%rax
mov %rax,0x8(%rsp)
xor %eax,%eax
cmp $0x9,%esi
je {a+0x40:x}
mov $0x48,%eax
syscall
cmp $0xfffffffffffff000,%rax
ja {a+0x68:x}
mov 0x8(%rsp),%rdx
sub %fs:0x28,%rdx
jne {a+0x7b:x}
add $0x18,%rsp
ret""")
    block(inner,a+0x68,f"mov $0xffffffffffffffc8,%rdx\nneg %eax\nmov %eax,%fs:(%rdx)\nmov $0xffffffff,%eax\njmp {a+0x28:x}")
    block(clone,c+0x21,f"cmp $0xffffffff,%eax\nje {c+0x2b:x}\nmov %eax,0x4(%rbx)\njmp {c+0x5c:x}")
    assert image.names[indirect_target(image,clone[c+0x2b])]=="__errno_location"
    block(clone,c+0x31,"movslq (%rax),%r14")
    functions = rip_address(clone[c+0x34],"mov","rax")
    block(clone,c+0x3b,"mov (%rax),%rax")
    table = rip_address(clone[c+0x3e],"lea","rcx")
    block(clone,c+0x45,f"cmp %rcx,%rax\njne {c+0x67:x}\nshl $0x20,%r14\nor $0x2,%r14\nmov %r14,0x8(%rbx)\nmov $0x1,%r14d")
    assert rip_address(clone[c+0x67],"lea","rdi")==table
    install = indirect_target(image,clone[c+0x6e])
    assert image.names[install].endswith("19set_functions_inner")
    setup = instructions(image.path,image.names[install],"T")
    assert rip_address(setup[install],"mov","rax")==functions
    block(setup,install+7,"mov %rdi,(%rax)\nret")
    block(clone,c+0x74,f"jmp {c+0x4a:x}")
    block(clone,c+0x5c,"mov %r14d,(%rbx)\nmov %rbx,%rax\npop %rbx\npop %r14\npop %rbp\nret")


def check_sink(image,sink,file):
    s,w = min(sink),min(file)
    block(sink,s,"push %r15\npush %r14\npush %rbx\nsub $0x10,%rsp\nmov %rdx,%rbx")
    assert indirect_target(image,sink[s+0xc]) == w
    block(file,w,"push %rbp\nmov %rsp,%rbp\npush %r14\npush %rbx\nmov (%rdi),%edi")
    assert image.names[indirect_target(image,file[w+9])] == "write"
    block(file,w+0xf,f"mov %rax,%rbx\nmov %rax,%rdx\ncmp $0xffffffffffffffff,%rax\njne {w+0x42:x}")
    block(file,w+0x42,"xor %eax,%eax\ncmp $0xffffffffffffffff,%rbx\nsete %al\npop %rbx\npop %r14\npop %rbp\nret")
    block(sink,s+0x12,f"cmp $0x1,%rax\njne {s+0x42:x}")
    block(sink,s+0x42,f"cmp %rdx,%rbx\njae {s+0x68:x}")
    block(sink,s+0x68,f"xor %eax,%eax\njmp {s+0xdd:x}")
    block(sink,s+0xdd,"add $0x10,%rsp\npop %rbx\npop %r14\npop %r15\nret")
    retry_errno(image,sink,file)


def check(image, finish, *, allocation_free_withheld=False):
    sink = routine(image,"ClientOutput","stdout4Sink5writeB4_")
    file = routine(image,"std2fsNtB5_4File","5Write5write",kind="T")
    clone = routine(image,"BorrowedFd18try_clone_to_owned",kind="T")
    b, s, w, c = map(min,(finish,sink,file,clone))
    cleanup = b + (0x109 if allocation_free_withheld else 0x13d)
    shift = -0x37 if allocation_free_withheld else 0
    b += shift
    block(finish,b+0x1fa,"movl $0x1,0x2c(%rsp)\nlea 0x30(%rsp),%rdi\nlea 0x2c(%rsp),%rsi")
    assert indirect_target(image,finish[b+0x20c]) == c
    check_duplicate(image,clone)
    block(finish,b+0x212,f"""cmpl $0x1,0x30(%rsp)
jne {b+0x220:x}
mov 0x38(%rsp),%r15
jmp {b+0x292:x}
mov 0x34(%rsp),%edi
mov %edi,0x1c(%rsp)
test %rbx,%rbx
je {b+0x278:x}
xor %r12d,%r12d
lea 0x1c(%rsp),%r14
movabs $0x1700000003,%r15
jmp {b+0x24c:x}
cmp $0x1,%rax
jne {b+0x285:x}
cmp %rbx,%r12
jae {b+0x274:x}""")
    block(finish,b+0x25d,f"""call {s:x}
test %rax,%rax
jne {b+0x241:x}
test %rdx,%rdx
je {b+0x288:x}""")
    block(finish,b+0x272,f"jb {b+0x24c:x}\nmov 0x1c(%rsp),%edi")
    for off in (0x278,0x28c):
        assert image.names[indirect_target(image,finish[b+off])] == "__libc_close"
    block(finish,b+0x27e,f"xor %eax,%eax\njmp {cleanup:x}\nmov %rdx,%r15\nmov 0x1c(%rsp),%edi")
    check_sink(image,sink,file)
    solve(solver_path(),write_cursor(finish,shift),["sat","unsat"])
    for off, replacement in ((0x24f,"sub %rbx,%rdx"),(0x252,"lea (%rsp,%r12,2),%rsi"),
                             (0x26c,"add %rbx,%r12")):
        changed = finish.copy()
        changed[b+off] = finish[b+off][0], replacement
        solve(solver_path(),write_cursor(changed,shift),["sat","sat"])
