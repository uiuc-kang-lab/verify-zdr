"""Check relative workspace addresses in the bounded BPE preparation and merge loops."""
import re

from check_composition_native import transfers
from check_rounds import FAMILIES
from check_wipe import block


def kernel(code, end, counters, writes, accesses):
    """Check every explicit array operand and every assignment to a cursor or base.

    The audited leaf/driver loops use x86 instructions with an
    explicit destination. Calls in update preserve r14 and rbp under SysV.
    Stop at the ordinary return, before any cold panic block.
    """
    actual_writes, actual_accesses = [], []
    for pc, (_, asm) in code.items():
        if pc >= end or "nop" in asm:
            continue
        op, _, args = asm.partition(" ")
        if op in {"push", "pop", "ret", "call", "je", "jne"}:
            # POP restores saved registers in the epilogue only.
            if op == "pop":
                assert all((ins.startswith(("pop ", "ret")) or re.fullmatch(r"mov %\w+,%\w+", ins)) for a, (_, ins) in code.items()
                           if pc <= a < end)
            continue
        assert op in {"mov", "movzbl", "add", "sub", "xor", "and", "lea",
                      "cmp", "test", "setb", "seta", "sete", "neg", "inc",
                      "dec", "decq", "cmovb", "sbb", "xorps", "movss", "movsd", "unpcklps",
                      "andps", "andnps", "movaps", "orps", "movlps"}, asm
        operands = re.split(r",(?![^()]*\))", args)
        dest = operands[-1]
        if op not in {"cmp", "test"} and dest.startswith("%") and FAMILIES.get(dest[1:]) in counters:
            actual_writes.append(asm)
        if op != "lea" and any("(" in arg and not re.fullmatch(r"(?:-?0x[0-9a-f]+)?\(%rsp\)", arg)
                               for arg in operands):
            actual_accesses.append(asm)
    assert actual_writes == writes, actual_writes
    assert actual_accesses == accesses, actual_accesses


def check(step, choose, neighbors, update, compact, *, paired=False):
    a, b, u, c = map(min, (choose, neighbors, update, compact))
    # The physical slice length is saved separately from the private logical
    # length. Both the neighbor sweep and compaction receive the former.
    start = min(step)
    block(step,start+0x13,f"""mov %rcx,%rbx
mov %rdx,%r15
mov %rsi,0x18(%rsp)
mov %rdi,%r12
lea 0x8(%rsp),%rdi
mov %rdx,%rsi
mov %rcx,%rdx
call {a:x}""")
    block(step,start+0x5f,f"""mov %r15,%rdi
mov %r12,%rsi
mov 0x18(%rsp),%r15
mov %r15,%rdx
mov %rbx,%rcx
mov %r14,%r8
mov %ebp,%r9d
call {u:x}
mov %r12,%rdi
mov %r15,%rsi
mov %rbx,%rdx
mov %r14,%rcx
mov %ebp,%r8d
mov %r13d,%r9d
call {c:x}""")
    block(update,u+0x4e,f"""mov %rsi,%rdi
mov %rdx,%rsi
mov %rax,%rdx
mov %r8,%rcx
call {b:x}""")
    # r9 briefly holds selected private data after the two array reads.
    # The next iteration restores it from the public successor r10.
    result = "rdi" if paired else "rax"
    rank = "eax" if paired else "ecx"
    base_write = [] if paired else ["mov %rdi,%rax"]
    kernel(choose,max(choose)+1,{"rsi","r9","r10",result},
           base_write+["xor %r9d,%r9d","lea 0x1(%r9),%r10",
            "xor %rbx,%r9","and -0x8(%rsp),%r9","mov %r10,%r9"],
           [f"mov (%rsi,%r9,8),%{rank}","mov 0x4(%rsi,%r9,8),%r8d",
            f"mov %{rank},0x8(%{result})",f"mov %r14,(%{result})",f"mov %r8d,0xc(%{result})"])
    assert transfers(choose,a,max(choose)+1)==[f"jne {a+0x20:x}","ret"]
    block(choose,a+0x7c,f"mov %r10,%r9\ncmp $0x104,%r10\njne {a+0x20:x}")
    block(choose,a+0x28,f"mov (%rsi,%r9,8),%{rank}\nlea 0x1(%r9),%r10")
    block(choose,a+0x40,"mov 0x4(%rsi,%r9,8),%r8d")
    block(choose,a+0x61,"xor %rbx,%r9")

    # At physical capacity 261 the zero-length exit is unreachable. The
    # private neighbor indices feed the masks, while r10 visits 0..260.
    kernel(neighbors,b+0x79,{"rdi","rsi","r8","r10"},
           ["mov $0x105,%r8d","cmovb %rsi,%r8","xor %r10d,%r10d","xor %esi,%esi",
            "mov (%rdi,%r10,4),%esi","xor %r11d,%esi","and -0x8(%rsp),%esi",
            "xor %r11d,%esi","inc %r10"], ["mov (%rdi,%r10,4),%esi"])
    block(neighbors,b,f"cmp $0x105,%rsi\nmov $0x105,%r8d\ncmovb %rsi,%r8\ntest %rsi,%rsi\nje {b+0x79:x}")
    block(neighbors,b+0x6d,f"inc %r10\ncmp %r10,%r8\njne {b+0x30:x}")

    # Cache row zero is primed before the loop. Each iteration reads the
    # next pair and overwrites both words of the current pair.
    kernel(update,max(update)+1,{"r14","rbp","r9"},
           ["mov %rdi,%r14","xor %ebp,%ebp",
            "movzbl %cl,%r9d","neg %r9","lea 0x1(%rbp),%r9","mov %r9,%rbp"],
           ["mov (%r14),%edx","mov 0x4(%r14),%r8d","mov 0x8(%r14,%rbp,8),%edx",
            "mov 0xc(%r14,%rbp,8),%r8d","mov %ecx,(%r14,%rbp,8)","mov %r10d,0x4(%r14,%rbp,8)"])
    block(update,u+(0x175 if paired else 0x185),f"mov %r9,%rbp\ncmp $0x104,%r9\njne {u+(0xc0 if paired else 0xd0):x}")

    # Physical capacity 261 gives limit 260. At the bounds check the
    # current cursor is 0..259, so the panic edge never fires.
    kernel(compact,c+0xb7,{"rdi","rsi","rbx","rax","r10","r11"},
           ["mov $0x105,%r10d","cmovb %rsi,%r10","dec %r10","xor %ebx,%ebx",
            "mov %rsi,%r11","sub $0x1,%r11","cmovb %rbx,%r11",
            "lea 0x1(%rbx),%rax","mov %rax,%rbx"],
           ["mov (%rdi,%rbx,4),%ebp","mov 0x4(%rdi,%rbx,4),%r12d","mov %ebp,(%rdi,%rbx,4)"])
    block(compact,c+0xc,f"cmp $0x105,%rsi\nmov $0x105,%r10d\ncmovb %rsi,%r10\ndec %r10\nje {c+0xaa:x}")
    block(compact,c+0x40,f"lea 0x1(%rbx),%rax\ncmp %rbx,%r11\nje {c+0xb7:x}")
    block(compact,c+0xa2,f"mov %rax,%rbx\ncmp %rax,%r10\njne {c+0x40:x}")


def check_initialization(prepare, gather, bpe, byte, pair, *, paired=False):
    p, g = map(min, (prepare, gather))
    # SysV callee-saved registers carry both array bases and the cursors
    # across the table calls. The enrolled raw input slice has length 261.
    block(prepare, p+0xb, """mov %rdx,%rbx
mov %rsi,%r14
mov %rdi,%r15
lea 0x8(%rdx),%r12
xor %r13d,%r13d""")
    block(prepare, p+0x20, f"""cmp %r13,%r14
je {p+(0x9a if paired else 0x9e):x}
movzbl (%r15,%r13,1),%edi
call {min(byte):x}
mov %eax,-0x8(%r12)
movq $0x0,-0x4(%r12)
inc %r13
add $0xc,%r12
cmp $0x105,%r13
jne {p+0x20:x}
mov (%rbx),%{'edi' if paired else 'esi'}
mov $0xc,%{'r14d' if paired else 'r15d'}""")
    if paired:
        block(prepare,p+0x60,f"""mov (%rbx,%r14,1),%ebp
mov $0x24f5b,%ecx
mov %ebp,%esi
xor %edx,%edx
call {min(pair):x}
mov %eax,-0x8(%rbx,%r14,1)
mov %edx,-0x4(%rbx,%r14,1)
add $0xc,%r14
mov %ebp,%edi
cmp $0xc3c,%r14
jne {p+0x60:x}""")
    else:
        block(prepare, p+0x60, f"""mov (%rbx,%r15,1),%ebp
mov $0x24f5b,%r8d
mov %r14,%rdi
mov %ebp,%edx
xor %ecx,%ecx
call {min(pair):x}
mov %eax,-0x8(%rbx,%r15,1)
mov %edx,-0x4(%rbx,%r15,1)
add $0xc,%r15
mov %ebp,%esi
cmp $0xc3c,%r15
jne {p+0x60:x}""")

    # The gather's private row number in rdx is only compared to r8.
    # SIMD reads the first two fields at once, after the last field.
    # In the new build the result pointer is saved in rax at entry.
    result = "rax" if gather[g][1]=="mov %rdi,%rax" else "rdi"
    value = "edi" if result=="rax" else "ecx"
    base_write = ["mov %rdi,%rax"] if result=="rax" else []
    kernel(gather, max(gather)+1, {"rsi", result, "rdx", "r8"},
           base_write+["add $0x8,%rsi", "xor %r8d,%r8d", "inc %r8", "add $0xc,%rsi"],
           [f"mov (%rsi),%{value}", "movsd -0x8(%rsi),%xmm2",
            f"mov %{value},0x8(%{result})", f"movlps %xmm0,(%{result})"])
    assert transfers(gather,g,max(gather)+1)==[f"jne {g+0x20:x}", "ret"]
    block(gather, g+0x26, "cmp %r8,%rdx\nsete %r10b")
    block(gather, g+0x6b, f"inc %r8\nadd $0xc,%rsi\ncmp $0x105,%r8\njne {g+0x20:x}")

    if bpe is None:
        return

    # At each nonempty, fitting piece, the scratch and cache destinations
    # restart at index zero even though the gathered row offset advances.
    b = min(bpe)
    block(bpe, b+0x1c, f"""mov %r8,%rsi
mov %rcx,%r12
mov %rdx,%rbx
mov 0x60(%rsp),%r8
test %rdx,%rdx
je {b+0x109:x}""")
    block(bpe, b+0x41, "mov 0x78(%rsp),%rcx\nmov 0x68(%rsp),%r13\nxor %r14d,%r14d")
    block(bpe, b+0x60, f"""mov %rcx,%r15
mov 0x70(%rsp),%rax
lea (%rax,%r14,1),%rdx
mov %rbp,%rdi
mov %r13,%rsi
call {g:x}
mov 0x1c(%rsp),%eax
mov %eax,(%r12,%r14,4)
cmp $0x105,%r14
je {b+0x139:x}
mov 0x20(%rsp),%rax
mov %r15,%rcx
mov %rax,(%r15,%r14,8)
inc %r14
cmp %r14,%rbx
jne {b+0x60:x}""")


def check_init_kernel(init, gather):
    i = min(init)
    assert transfers(init,i,max(init)+1)==[f"call {gather:x}",f"je {i+0x7b:x}",
                                           f"jne {i+0x50:x}",f"jne {i+0x90:x}","ret"]
    kernel(init,max(init)+1,{"rbx","r12","r14","r15","rax","rdx","rcx"},
           ["mov %r9,%rbx","mov %r8,%r12","mov %rcx,%r15","mov %rdx,%r14","mov %rsi,%rdx",
            "mov $0x105,%eax","cmovb %r12,%rax","mov 0xc(%rsp),%ecx","xor %edx,%edx",
            "inc %rdx","mov 0x40(%rsp),%rax","xor %ecx,%ecx","mov %rsp,%rdx","inc %rcx"],
           ["mov (%r15,%rdx,4),%r8d","mov %edi,(%r15,%rdx,4)","movsd (%rbx,%rcx,8),%xmm2",
            "movlps %xmm1,(%rbx,%rcx,8)","decq (%rax)"])
    block(init,i+0x27,f"cmp $0x105,%r12\nmov $0x105,%eax\ncmovb %r12,%rax\ntest %r12,%r12\nje {i+0x7b:x}")
    block(init,i+0x73,f"inc %rdx\ncmp %rdx,%rax\njne {i+0x50:x}")
    block(init,i+0xc6,f"inc %rcx\ncmp $0x105,%rcx\njne {i+0x90:x}\ndecq (%rax)")


def fixed_budget(code, join, prepare, step, finish, gather):
    from check_timed_poll import dominates
    init = code("14initialization10initialize")
    drain = code("14initialization5drain")
    i, d, j = map(min, (init, drain, join))
    check_init_kernel(init, gather)
    block(drain,d+0x30,f"""mov %rbx,(%rsp)
mov $0x105,%edx
mov %r13,%rdi
xor %esi,%esi
mov %r12,%rcx
mov %r15,%r8
mov %r14,%r9
call {i:x}
cmpq $0x0,(%rbx)
jne {d+0x30:x}""")
    assert transfers(drain,d,max(drain)+1)==[f"je {d+0x5f:x}",f"call {i:x}",f"jne {d+0x30:x}","ret"]
    block(join,j+0x1ef,f"""movq $0x104,0x68(%rsp)
movq $0x105,0x70(%rsp)
mov 0x40(%rsp),%rdi
mov %rbx,%rsi
mov %r13,%rdx
call {prepare:x}""")
    block(join,j+0x51d,"lea 0x70(%rsp),%r13\nlea 0x29b8(%rsp),%r14")
    block(join,j+0x530,f"""lea (%r12,%rbp,1),%rsi
mov %r13,(%rsp)
mov %r14,%rdi
mov %r12,%rdx
mov %r15,%rcx
mov 0x30(%rsp),%r8
lea 0x2190(%rsp),%r9
call {i:x}
mov 0x48(%rsp),%rcx
inc %r12
cmp %r12,%rcx
jne {j+0x530:x}""")
    block(join,j+0x59f,f"call {step:x}\ndec %r14\njne {j+0x590:x}")
    block(join,j+0x628,f"""lea 0x70(%rsp),%r8
lea 0x29b8(%rsp),%rbx
mov %rbx,%rdi
mov %r15,%rsi
mov %r12,%rdx
lea 0x2190(%rsp),%r14
mov %r14,%rcx
call {d:x}
lea 0x68(%rsp),%rcx
mov %r15,%rdi
mov %r12,%rsi
mov %r14,%rdx
call {finish:x}""")
    returns = [pc for pc, (_, asm) in join.items() if asm=="ret"]
    assert returns == [j+0x6f2]
    for offset in (0x1f8,0x20c,0x649,0x65c):
        pc = j+offset
        dominates(join, returns[0], (pc,join[pc][0]))


def paired_budget(code, join, driver, prepare, step, finish, gather):
    from check_timed_poll import dominates
    init = code("14initialization10initialize")
    cycle = code("6paired5cycle")
    drain = code("14initialization5drain")
    c, d, j, e = map(min, (cycle, drain, join, driver))
    check_init_kernel(init, gather)
    assert transfers(cycle,c,max(cycle)+1)==[f"call {min(init):x}",f"call {step:x}","ret"]
    block(cycle,c+0xb,f"""mov %r9,%rbx
mov %r8,%r14
mov %rcx,%r15
mov 0x40(%rsp),%r12
movq $0x1,0x8(%rsp)
lea 0x8(%rsp),%rax
mov %rax,(%rsp)
call {min(init):x}
movq $0x1,0x10(%rsp)
lea 0x10(%rsp),%r8
mov %r15,%rdi
mov %r14,%rsi
mov %rbx,%rdx
mov %r12,%rcx
call {step:x}""")

    # LLVM folded the two draining routines into one loop. A distinct
    # record counter is passed to it each time.
    assert d==finish
    assert transfers(drain,d,max(drain)+1)==[f"je {d+0x59:x}",f"call {c:x}",f"jb {d+0x30:x}","ret"]
    block(drain,d+0xb,f"mov (%r8),%rbp\ntest %rbp,%rbp\nje {d+0x59:x}\nmov %r8,%rbx")
    block(drain,d+0x22,"dec %rbp")
    block(drain,d+0x30,f"""movq $0x1,(%rsp)
mov $0x105,%edx
mov %r13,%rdi
xor %esi,%esi
mov %r12,%rcx
mov %r15,%r8
mov %r14,%r9
call {c:x}
mov %rbp,(%rbx)
add $0xffffffffffffffff,%rbp
jb {d+0x30:x}""")
    block(join,j+0x1e9,f"""movq $0x104,0x18(%rsp)
movq $0x105,0x48(%rsp)
mov %rbp,%rdi
mov %r13,%rsi
mov %r14,%rdx
call {prepare:x}
sub $0x8,%rsp
lea 0x58(%rsp),%rax
lea 0x20(%rsp),%rcx
lea 0x50(%rsp),%rbp""")
    block(join,j+0x24d,f"""call {e:x}
add $0x30,%rsp
mov %r14,%rdi
mov %r15,%rsi
mov %r13,%rdx
mov %r12,%rcx
mov %rbp,%r8
call {d:x}
mov %r14,%rdi
mov %r15,%rsi
mov %r13,%rdx
mov %r12,%rcx
lea 0x18(%rsp),%r8
call {d:x}""")
    assert transfers(driver,e,max(driver)+1).count(f"call {c:x}")==2
    block(driver,e+0x3f0,f"""mov 0x48(%rsp),%rax
lea (%rax,%r13,1),%rsi
movq $0x1,(%rsp)
mov %r15,%rdi
mov %r13,%rdx
mov 0x178(%rsp),%rcx
mov %r14,%r8
mov 0x90(%rsp),%r9
call {c:x}
mov 0x88(%rsp),%rcx
lea (%rbx,%r12,1),%rax
mov 0xf0(%rsp),%rdx
mov %rax,(%rdx)
inc %r13
dec %r12
cmp %r13,%rcx
jne {e+0x3f0:x}""")
    block(driver,e+0x480,f"""mov %r15,(%rsp)
mov $0x105,%edx
mov %rbx,%rdi
xor %esi,%esi
mov 0x178(%rsp),%rcx
mov %r8,%r15
mov 0x90(%rsp),%r9
call {c:x}
mov %r15,%r8
mov %rax,%r15
dec %r14
mov 0x80(%rsp),%rax
mov %r14,(%rax)
dec %r12
jne {e+0x480:x}""")
    returns = [pc for pc, (_, asm) in join.items() if asm=="ret"]
    assert returns==[j+0x316]
    for offset in (0x1e9,0x1f2,0x204,0x24d,0x265,0x27b):
        pc=j+offset
        dominates(join,returns[0],(pc,join[pc][0]))


def instruction_count(body, branches, callees, *, take_last=()):
    """Count one completed call along the audited branch and call schedule.

    Each branch maps to (taken visits, total visits). Taken visits come
    first except for exit branches explicitly listed in take_last.
    A callee summary excludes the caller's call instruction.
    """
    entry = min(body)
    pc = entry
    visits = dict.fromkeys(branches, 0)
    count = 0
    for _ in range(100_000):
        following, asm = body[pc]
        opcode, *args = asm.split()
        count += 1
        if opcode == "ret":
            assert all(visits[k] == total for k, (_, total) in branches.items())
            return count
        if opcode == "call":
            count += callees[int(args[0], 16)]
        elif opcode == "jmp":
            following = int(args[0], 16)
        elif opcode.startswith("j"):
            offset = pc - entry
            taken, total = branches[offset]
            assert visits[offset] < total
            take = visits[offset] >= total - taken if offset in take_last else visits[offset] < taken
            if take:
                following = int(args[0], 16)
            visits[offset] += 1
        pc = following
    raise AssertionError("native BPE path exceeded its local loop budget")


def paired_instruction_counts(code):
    # Trip counts use the checked public extents in the native workspace
    # and table audits. Memoize callees so no expansion of the tree is needed.
    totals = {}

    def record(name, branches):
        body = code(name)
        count = instruction_count(body, branches, totals)
        totals[min(body)] = count
        return count

    pair = code("10bpe_tables4pair")
    root = min(pair)
    rows = 151387
    # Count the two call instructions locally and add descendant bodies
    # by tree cardinality (one empty child more than nonempty nodes).
    empty = instruction_count(pair, {0x14: (0, 1)}, {})
    inner = instruction_count(pair, {0x14: (1, 1), 0x3b: (0, 1)}, {root: 0})
    totals[root] = rows * inner + (rows + 1) * empty
    record("10bpe_tables10byte_token", {0x4b: (255, 256)})
    prepare = record("11bounded_bpe7prepare", {0x23: (0, 261), 0x4b: (260, 261), 0x89: (259, 260)})
    record("13bpe_neighbors6choose", {0x86: (259, 260)})
    record("13bpe_neighbors9neighbors", {0x14: (0, 1), 0x73: (260, 261)})
    record("13bpe_neighbors7compact", {0x20: (0, 1), 0x47: (0, 260), 0xa8: (259, 260)})
    record("13bpe_neighbors6update", {0x17f: (259, 260)})
    record("11bounded_bpe4step", {})
    record("11bounded_bpe6gather", {0x79: (260, 261)})
    record("14initialization10initialize", {0x3a: (0, 1), 0x79: (260, 261), 0xd0: (260, 261)})
    cycle = record("6paired5cycle", {})
    return prepare, cycle
