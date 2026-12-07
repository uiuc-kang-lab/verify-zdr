"""Bind the result of each compiled combining-class search node to the source recurrence."""
from check_client_reply import solve
from check_pack_bounds import solver_path
from check_table_values import query
from check_token import Lift
from check_wipe import block


def selection(body):
    b = min(body)
    m = Lift()
    for operand, name in (("%r12d", "scalar"), ("%ebp", "left"), ("%eax", "right"),
                          ("(%r14,%r13,1)", "key"), ("0x4(%r13,%rbx,8)", "value")):
        m.write(operand, m.var(name, 32), 32)
    m.block(body, b+0x52, b+0x84)
    expected = "(ite (= scalar key) value (ite (bvult scalar key) left right))"
    return query(m, [f"(= {m.read('%eax',32)} {expected})"])


def check(body):
    b = min(body)
    # check_classes binds both recursive calls, the midpoint, and its two
    # little-endian table words. Check the empty return and callee-saved
    # frame, including EBP holding the left result across the right call.
    block(body, b, """push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
push %rax
xor %eax,%eax""")
    block(body, b+0x84, """add $0x8,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    solver = solver_path()
    solve(solver, selection(body), ["sat", "unsat"])
    for off, original, mutation in ((0x5a, "sete %dl", "setne %dl"),
                                    (0x67, "and (%rsp),%ebp", "or (%rsp),%ebp")):
        block(body, b+off, original)
        changed = body.copy()
        changed[b+off] = body[b+off][0], mutation
        solve(solver, selection(changed), ["sat", "sat"])
