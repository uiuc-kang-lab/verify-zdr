"""Check the native 261-row winner fold against record_piece_merges::choose_row."""
from check_client_reply import solve
from check_pack_bounds import solver_path
from check_rounds import FAMILIES
from check_token import Lift, bv, resize
from check_wipe import block


def row_step(body, start, end):
    # Rust's shared row array, output tuple and the callee's scratch are live
    # disjoint storage. Within a row these are byte offsets 0, 4, and 8.
    memory = {
        "mov -0x8(%rsi),%ecx", "mov -0x4(%rsi),%r8d", "and (%rsi),%r15b",
        "mov %r15d,-0xc(%rsp)", "and -0xc(%rsp),%ecx",
        "mov %r15d,-0x8(%rsp)", "and -0x8(%rsp),%eax",
        "mov %r15d,-0x4(%rsp)", "and -0x4(%rsp),%r8d",
    }
    for pc, (_, asm) in body.items():
        if start <= pc < end:
            dst = asm.split()[-1].split(",")[-1]
            if "(" in asm and asm not in memory:
                raise ValueError(f"unexpected chooser memory access: {asm}")
            if dst.startswith("%") and FAMILIES[dst[1:]] in {"rsp", "rsi", "rdi"}:
                raise ValueError(f"chooser changes a storage base: {asm}")

    m = Lift()
    old_rank, old_pos, old_token = [m.var(name, 32) for name in ("old_rank", "old_pos", "old_token")]
    row_rank, row_token = [m.var(name, 32) for name in ("row_rank", "row_token")]
    internal = m.var("internal", 1)
    index = m.var("index")
    for reg, value in (("%ecx",old_rank), ("%eax",old_pos), ("%r8d",old_token),
                       ("-0x8(%rsi)",row_rank), ("-0x4(%rsi)",row_token)):
        m.write(reg, value, 32)
    m.write("(%rsi)", resize(internal, 1, 8), 8)
    m.write("%r11", index, 64)
    m.block(body, start, end)

    # The strict unsigned comparison retains the first equally ranked row.
    take = f"(and (= {internal} #b1) (bvult {row_rank} {old_rank}))"
    for reg, yes, no in (("%ecx",row_rank,old_rank), ("%eax",resize(index,64,32),old_pos),
                         ("%r8d",row_token,old_token)):
        m.checks.append(f"(= {m.read(reg,32)} (ite {take} {yes} {no}))")
    m.checks.append(f"(= {m.read('%r11',64)} (bvadd {index} {bv(1,64)}))")
    return "\n".join(m.lines + [f"(assert (bvult {index} {bv(261,64)}))", "(check-sat)",
                               f"(assert (not (and {' '.join(m.checks)})))", "(check-sat)"])


def check(image, code):
    body = code("19record_piece_merges10choose_row")
    start = block(body, min(body), """push %rbp
push %r15
push %r14
push %rbx
add $0x8,%rsi
xor %r8d,%r8d
mov $0x105,%eax
mov $0xffffffff,%ecx
lea -0xc(%rsp),%rdx
lea -0x8(%rsp),%r9
lea -0x4(%rsp),%r10
xor %r11d,%r11d
nopl 0x0(%rax)""")
    end, = (pc for pc, (_, asm) in body.items() if asm == "add $0xc,%rsi")
    block(body, end, f"""add $0xc,%rsi
cmp $0x105,%r11
jne {start:x}
mov %ecx,(%rdi)
mov %eax,0x4(%rdi)
mov %r8d,0x8(%rdi)
pop %rbx
pop %r14
pop %r15
pop %rbp
ret""")
    solver = solver_path()
    solve(solver, row_step(body, start, end), ["sat", "unsat"])
    # Both mutations preserve the loop shape, memory operations and addresses.
    for original, replacement in (("setb %r15b", "sete %r15b"), ("mov %r8d,%ebx", "mov %eax,%ebx")):
        pc, = (pc for pc, (_, asm) in body.items() if asm == original)
        changed = body.copy()
        changed[pc] = body[pc][0], replacement
        solve(solver, row_step(changed, start, end), ["sat", "sat"])
