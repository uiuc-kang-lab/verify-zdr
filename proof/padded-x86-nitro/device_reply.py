"""Interpret the ordinary ne_do_request return paths in the pinned parent kernel."""

BASE = 0xffffffff81000000
LOW, HIGH = -(1 << 31), (1 << 31) - 1


def check(ok, reason):
    if not ok:
        raise ValueError(reason)


def reply_paths(code):
    fall = dict(zip(code, list(code)[1:]))
    def sequence(start, ops):
        for op in ops:
            check(code[start] == op, f"request instruction {start:x}")
            start = fall[start]

    sequence(0xba48ad, ["mov DWORD PTR [r13+0x0],0x0", "mov rdx,r14", "mov rsi,rbx",
                        "mov r13,QWORD PTR [rbp+0x140]", "mov rax,QWORD PTR [r13+0x58]",
                        "lea rdi,[rax+0x10]", "call 0xffffffff8197c740",
                        "mov rsi,QWORD PTR [r13+0x58]", "mov edi,DWORD PTR [rsp+0x14]",
                        "add rsi,0x4", "call 0xffffffff81940cf0"])
    sequence(0xba48f2, ["mov rax,QWORD PTR [rbp+0x140]", "mov rdx,QWORD PTR [rsp]", "mov rdi,r12",
                        "mov rsi,QWORD PTR [rax+0x58]", "add rsi,0x100", "call 0xffffffff8197c680",
                        "mov rax,QWORD PTR [rsp+0x8]", "mov DWORD PTR [rax],0x0",
                        "mov r14d,DWORD PTR [r12]", "test r14d,r14d"])
    sequence(0xba4a18, ["mov eax,0xfffffeec", "sub eax,r14d", "cmp eax,0x16", "ja 0xffffffff81ba4a73"])
    sequence(0xba4946, ["add rsp,0x48", "mov eax,r14d", "pop rbx", "pop rbp", "pop r12",
                        "pop r13", "pop r14", "pop r15", "jmp 0xffffffff81e9ac70"])
    for pc, op in {0xba4836:"mov DWORD PTR [rsp+0x14],esi", 0xba483a:"mov QWORD PTR [rsp],r9",
                   0xba4863:"mov rbx,rdx", 0xba486f:"mov r14,rcx", 0xba487f:"mov r12,r8",
                   0xba48a8:"call 0xffffffff81e93360", 0xba492e:"call 0xffffffff81e91790"}.items():
        check(code[pc] == op, "request setup")
    # r14 initially carries a length or a wait-queue pointer. Only interpret
    # it as a return value after a status load or an explicit error assignment.
    transitions = {0xba48a8:("initial","locked"), 0xba48ca:("locked","payload"),
                   0xba48db:("payload","command"), 0xba490b:("command","reply")}
    todo = [(min(code), "initial", None, False)]
    seen = set()
    outcomes = set()
    while todo:
        state = todo.pop()
        if state in seen:
            continue
        seen.add(state)
        pc, stage, value, accepted = state
        op = code[pc]
        if pc in transitions:
            before, stage_after = transitions[pc]
            check(stage == before, "unordered MMIO transfer")
            stage = stage_after
        if pc == 0xba491b:
            check(stage == "reply", "status without reply")
            value = (LOW, HIGH)
        elif op.startswith("mov r14d,0x"):
            imm = int(op.split(",")[1], 16)
            n = imm if imm <= HIGH else imm - (1 << 32)
            value = (n, n)
        elif op == "xor r14d,r14d":
            value = (0, 0)
        elif op == "sub r14d,0x100":
            lo, hi = value
            check(LOW <= lo-256 <= hi-256 < 0, "error conversion overflow")
            value = (lo-256, hi-256)
        if pc == 0xba4922:
            check(op == "js 0xffffffff81ba4a18" and value == (LOW, HIGH), "signed reply test")
            todo.extend([(0xba4a18, stage, (LOW,-1), False), (fall[pc], stage, (0,HIGH), True)])
            continue
        if pc == 0xba4a23:
            # For negative int32 x, unsigned(-276 - x) <= 22 iff -298 <= x <= -276.
            check(value == (LOW,-1), "unqualified error translation")
            todo.extend([(0xba4a73, stage, (LOW,-299), False), (0xba4a73, stage, (-275,-1), False),
                         (fall[pc], stage, (-298,-276), False)])
            continue
        if pc == 0xba494a:
            check(value is not None, "unknown request result")
            if value[1] >= 0:
                check(value == (0,0) and accepted and stage == "reply", "success without nonnegative reply")
                outcomes.add("accepted")
            else:
                outcomes.add("error")
            continue  # exact epilogue above
        if op == "call 0xffffffff81e8b2f0":
            continue
        if op.startswith("j"):
            branch, target = op.split()
            todo.append((int(target, 16)-BASE, stage, value, accepted))
            if branch == "jmp":
                continue
        todo.append((fall[pc], stage, value, accepted))
    check(outcomes == {"accepted","error"}, "missing return class")
    return len(seen)
