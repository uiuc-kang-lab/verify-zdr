"""Check the pinned glibc forced-unwind stop function with an empty cleanup list."""
from triton import ARCH, EXCEPTION, OPCODE, Instruction, MemoryAccess, SOLVER_STATE, TritonContext


def verify_empty_stop(image, end, reached):
    ctx = TritonContext(ARCH.X86_64)
    ast, regs = ctx.getAstContext(), ctx.registers
    tls, frame, context, stack = 0x1200000, 0x1400000, 0x1600000, 0x1800008
    caller, longjmp = 0x2000000, 0x4fd1f0

    def word(n):
        return ast.bv(n, 64)

    def store(address, value):
        ctx.setConcreteMemoryValue(MemoryAccess(address, 8), value)

    def symbolic_word(address, seed):
        store(address, seed)
        return ast.variable(ctx.symbolizeMemory(MemoryAccess(address, 8)))

    for register, value in ((regs.fs, tls), (regs.rsp, stack), (regs.r8, context),
                            (regs.r9, frame), (regs.rsi, 16 if end else 0)):
        ctx.setConcreteRegisterValue(register, value)
    actions = ast.variable(ctx.symbolizeRegister(regs.rsi))
    store(stack, caller)
    store(tls + 0x10, tls)
    store(tls + 0x2f8, 0)
    base = symbolic_word(tls + 0x698, 0) + symbolic_word(tls + 0x690, 0)
    guard = symbolic_word(tls + 0x30, 0)
    encoded = symbolic_word(frame + 0x30, 2 << 17)
    cfa = symbolic_word(context + 0x90, 2 if reached else 1)
    saved_sp = (ast.bvlshr(encoded, word(17)) | (encoded << 47)) ^ guard
    threshold = ast.bvuge(cfa - base, saved_sp - base)
    end_bit = (actions & word(16)) != word(0)
    domain = end_bit if end else ast.land([ast.lnot(end_bit), threshold if reached else ast.lnot(threshold)])
    if not ctx.isSat(domain):
        raise ValueError("empty callback case")
    preserved = {reg.getName(): ast.variable(ctx.symbolizeRegister(reg)) for reg in
                 (regs.rbx, regs.rbp, regs.r12, regs.r13, regs.r14, regs.r15)}

    def check(fact, label):
        _, status, _ = ctx.getModel(ast.land([domain, ast.lnot(fact)]), status=True)
        if status != SOLVER_STATE.UNSAT:
            raise ValueError(label)

    pc = 0x4fd010
    for _ in range(64):
        instruction = Instruction(pc, image(pc, 16))
        prior_sp = ctx.getRegisterAst(regs.rsp)
        if ctx.processing(instruction) != EXCEPTION.NO_FAULT:
            raise ValueError("unsupported stop instruction")
        for access, _ in instruction.getStoreAccess():
            address = access.getAddress()
            if not stack - 64 <= address <= stack - access.getSize():
                raise ValueError("stop callback wrote outside its stack")
            if instruction.getType() not in (OPCODE.X86.PUSH, OPCODE.X86.CALL) or access.getSize() != 8:
                raise ValueError("unexpected callback store")
            check(prior_sp == word(address + 8), "symbolic callback write address")
        pc = ctx.getConcreteRegisterValue(regs.rip)
        if instruction.isControlFlow():
            check(ctx.getRegisterAst(regs.rip) == word(pc), "stop callback decision")
        if pc in (caller, longjmp):
            break
    if pc != (longjmp if end or reached else caller):
        raise ValueError("stop callback destination")
    if pc == longjmp:
        check(ast.land([ctx.getRegisterAst(regs.rdi) == word(frame),
                        ctx.getRegisterAst(regs.rsi) == word(1)]), "longjmp operands")
    else:
        check(ast.land([ctx.getRegisterAst(regs.rax) == word(0),
                        ctx.getRegisterAst(regs.rsp) == word(stack + 8)] +
                       [ctx.getRegisterAst(getattr(regs, name)) == value
                        for name, value in preserved.items()]), "continue unwind ABI")


def verify_startup_cancellation(image, last_thread):
    """Compose the startup setjmp with a cancellation jump to that same live frame."""
    ctx = TritonContext(ARCH.X86_64)
    ast, regs = ctx.getAstContext(), ctx.registers
    tls, entry_stack, main = 0x1200000, 0x1800008, 0x1cc3e0
    saved_stack = entry_stack - 0x98
    frame = saved_stack + 0x20
    thread_count = MemoryAccess(0x5f7040, 4)
    def word(value):
        return ast.bv(value, 64)

    def mem(address):
        return ctx.getMemoryAst(MemoryAccess(address, 8))

    def symbolic(address):
        return ast.variable(ctx.symbolizeMemory(MemoryAccess(address, 8)))

    ctx.setConcreteMemoryValue(thread_count, 1 if last_thread else 2)
    count = ast.variable(ctx.symbolizeMemory(thread_count))
    one = ast.bv(1, 32)
    domain = count == one if last_thread else ast.bvugt(count, one)
    if not ctx.isSat(domain):
        raise ValueError("empty startup thread-count case")

    def check(fact, label):
        _, status, _ = ctx.getModel(ast.land([domain, ast.lnot(fact)]), status=True)
        if status != SOLVER_STATE.UNSAT:
            raise ValueError(label)

    def follow(pc, target):
        for _ in range(100):
            if pc == target:
                return
            op = Instruction(pc, image(pc, 16))
            if ctx.processing(op) != EXCEPTION.NO_FAULT:
                raise ValueError("unsupported startup instruction")
            pc = ctx.getConcreteRegisterValue(regs.rip)
            if op.isControlFlow():
                check(ctx.getRegisterAst(regs.rip) == word(pc), "startup control flow")
        raise ValueError("missed startup continuation")

    ctx.setConcreteRegisterValue(regs.fs, tls)
    ctx.setConcreteRegisterValue(regs.rsp, entry_stack)
    ctx.setConcreteRegisterValue(regs.rdi, main)
    ctx.setConcreteMemoryValue(MemoryAccess(tls + 0x10, 8), tls)
    guard = symbolic(tls + 0x30)
    for slot in range(0, 0x58, 8):
        symbolic(frame + slot)
    old_frame, old_head = symbolic(tls + 0x300), symbolic(tls + 0x2f8)
    saved = {reg.getName(): ast.variable(ctx.symbolizeRegister(reg)) for reg in
             (regs.rbx, regs.rbp, regs.r12, regs.r13, regs.r14, regs.r15)}
    follow(0x4afdf0, main)
    check(ast.land([mem(tls + 0x30) == guard,
                    ctx.getMemoryAst(MemoryAccess(frame + 0x40, 4)) == ast.bv(0, 32),
                    mem(tls + 0x300) == word(frame), mem(frame + 0x48) == old_frame,
                    mem(frame + 0x50) == old_head]), "startup cancellation registration")

    # At the stop callback's longjmp boundary the selected frame is still
    # live and intact, the guard is unchanged and the current list is empty.
    ctx.setConcreteMemoryValue(MemoryAccess(tls + 0x2f8, 8), 0)
    ctx.setConcreteMemoryValue(MemoryAccess(tls + 0x610, 1), 0)
    ctx.setConcreteRegisterValue(regs.rsp, entry_stack - 0x1000)
    ctx.setConcreteRegisterValue(regs.rdi, frame)
    ctx.setConcreteRegisterValue(regs.rsi, 1)
    for name in saved:
        ctx.symbolizeRegister(getattr(regs, name))
    follow(0x4fd1f0, 0x4afe0f)
    check(ast.land([ctx.getRegisterAst(regs.rsp) == word(saved_stack),
                    ctx.getRegisterAst(regs.rax) == word(1)] +
                   [ctx.getRegisterAst(getattr(regs, name)) == value
                    for name, value in saved.items()]), "restored startup context")
    follow(0x4afe0f, 0x4f9680)
    follow(0x4f9680, 0x4b3940 if last_thread else 0x4afe74)
    check(ctx.getMemoryAst(thread_count) == count - one, "cancellation thread count")
    check(ctx.getRegisterAst(regs.rdi) == word(0), "cancellation exit status")
    if not last_thread:
        if image(0x4afe74, 2) != b"\x0f\x05":
            raise ValueError("changed thread exit instruction")
        check(ctx.getRegisterAst(regs.rax) == word(60), "cancellation thread exit syscall")
