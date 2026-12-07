"""Check branch and address equality in the enrolled attention caller."""
from collections import deque
import re

from check_attention import register_bytes, transfer
from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_wipe import block


def check(image):
    code = instructions(image.path, "17decoder_attention3run", "T")
    b = min(code)
    # Pin the stack frame. The three caller stack arguments (scratch length,
    # output pointer and output length) and all six register arguments agree.
    entry = block(code,b,"push %rbp\npush %r15\npush %r14\npush %r13\npush %r12\npush %rbx\nsub $0xb8,%rsp")
    done = b+0x8d5
    block(code,done,"mov %r9d,%eax\nadd $0xb8,%rsp\npop %rbx\npop %r12\npop %r13\npop %r14\npop %r15\npop %rbp\nret")
    descriptors = {0x34:"mov (%rdi),%r10",0x48:"mov 0x8(%rdi),%r12",
        0x6e:"mov 0x20(%rdi),%rcx",0x72:"testb $0x1,0x40(%rdi)",
        0xa2:"mov 0x28(%rdi),%rdx",0xa6:"mov 0x38(%rdi),%rax",0xaf:"mov 0x30(%rdi),%rax"}
    for offset,inst in descriptors.items():
        block(code,b+offset,inst)
    assert not any(op.split(",")[-1] in ("%rdi","%edi","%di","%dil") or op.startswith("call")
                   for pc,(_,op) in code.items() if entry<=pc<b+0xb6)
    # Sanction only the three incoming stack words as public. All explicit
    # frame reads lie below them or at these exact aligned displacements.
    # RSP is constant between the checked prologue and epilogue.
    for pc,(_,op) in code.items():
        if pc < entry or done <= pc <= done+0x14:
            continue
        if "(%rsp" in op:
            for disp in re.findall(r"(0x[0-9a-f]+)?\(%rsp\)",op):
                assert int(disp or "0",16) < 0xb8 or int(disp,16) in (0xf0,0xf8,0x100)
            assert "(%rsp," not in op
        assert not op.startswith(("push","pop")) and not op.endswith(",%rsp")
    # On either route into the out-of-line cache lookup, RSI is the original
    # descriptor. One route reloads the saved pointer, the other uses RBX.
    block(code,b+0x10a,"mov %rdi,0x80(%rsp)")
    writers = [op for _,op in code.values() if op.endswith(",0x80(%rsp)")]
    assert writers == ["mov %rdi,0x80(%rsp)"]
    block(code,b+0x86a,f"mov 0x80(%rsp),%rsi\njmp {b+0x8a4:x}")
    block(code,b+0x82b,"mov %rdi,%rbx")
    block(code,b+0x8a1,"mov %rbx,%rsi")
    from check_timed_poll import dominates_any
    dominates_any(code,b+0x8b8,((b+0x872,b+0x8a4),(b+0x8a1,b+0x8a4)))
    def function(suffix):
        addr, = [a for a,n in image.names.items() if n.endswith(suffix)]
        return addr
    sqrt, div, exp = [function(suffix) for suffix in ("4sqrt5sqrtf","15v3_binary32_div11v3_div_bits","7v3_math3exp")]
    loads = {}
    for offset,expected in ((0x101,sqrt),(0x201,div),(0x7f5,sqrt)):
        end,op = code[b+offset]
        match = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rcx",op)
        assert match and end+int(match[1],16) == expected
        loads[b+offset] = expected
    block(code,b+0x325,f"call {exp:x}")
    assert indirect_target(image,code[b+0x369]) == div
    assert image.names[indirect_target(image,code[b+0x385])] == "memset"
    assert all(code[b+offset][1]=="call *%rcx" for offset in (0x134,0x268))
    for off in (0x818,0x836):
        assert indirect_target(image,code[b+off]) == sqrt
    panic = {}
    for off in (0x864,0x885,0x901,0x947,0x997,0x9ac,0x9c1,0x9d4,0xa11):
        bounds = off in (0x9c1,0x9d4)
        assert image.names[indirect_target(image,code[b+off])].endswith(
            "18panic_bounds_check" if bounds else "16slice_index_fail")
        panic[b+off] = ("%rdi","%rsi","%rdx") if bounds else ("%rdi","%rsi","%rdx","%rcx")
    assert image.names[indirect_target(image,code[b+0x8b8])].endswith("5cacheNtB2_7KvCache6record")
    block(code,b+0x8ac,"add $0x20,%rsi\nlea 0x58(%rsp),%rdi\nmov %r13,%rdx")
    block(code,b+0x8be,f"cmpq $0x0,0x58(%rsp)\njne {b+0x9da:x}")
    # Callees receive their scalar data via the ABI. Cache backing, scratch,
    # output and this frame must be disjoint as required by the Rust caller.
    def call_check(pc,secrets):
        if pc in (b+0x134,b+0x268):
            if register_bytes("%rcx") & secrets:
                raise ValueError("private indirect helper target")
        elif pc==b+0x385:
            if any(register_bytes(r) & secrets for r in ("%rdi","%rsi","%rdx")):
                raise ValueError("private attention fill arguments")
        elif pc == b+0x8b8:
            if any(register_bytes(r) & secrets for r in ("%rdi","%rsi","%rdx")):
                raise ValueError("private cache lookup argument")
            # All returns from KvCache::record write a common pointer tag and
            # at least one common byte at +8. A failed lookup can leave the
            # other seven prior bytes in place.
            secrets.difference_update(range(0x58,0x61))
            secrets.update(range(0x61,0x68))
        elif pc not in (b+0x325,b+0x369,b+0x818,b+0x836):
            raise ValueError("unclassified attention helper")
    stack = set(range(0xf0)) | set(range(0x108,0x110))
    # 0xf0, 0xf8 and 0x100 are the only initialized incoming public stack
    # arguments. Arbitrary padding and saved GPR words start private.
    unknown = {"simd","tensor","flags",*stack}
    for reg in ("%rax","%rbp","%rbx","%r10","%r11","%r12","%r13","%r14","%r15"):
        unknown.update(register_bytes(reg))
    def flow(body):
        states = {entry:(unknown,{None})}
        pending = deque([entry])
        boundaries=set()
        while pending:
            pc = pending.popleft()
            secret,targets=states[pc]
            secret=secret.copy()
            off=pc-b
            _,op=body[pc]
            if pc in panic:
                if any(register_bytes(r)&secret for r in panic[pc]):
                    raise ValueError("private panic argument")
                boundaries.add(pc)
                continue
            if off in (0x134,0x268):
                expected = sqrt if off==0x134 else div
                if targets!={expected}:
                    raise ValueError("unbound register-call target")
            if pc in loads:
                targets = {loads[pc]}
            elif op.startswith("call") or re.search(r",%(rcx|ecx|cx|cl|ch)$",op):
                # Compares only read their operands; forgetting the target at
                # such a site is conservative.
                targets = {None}
            for nxt in transfer(body,pc,secret,b,(),descriptor_sites=descriptors,check_call=call_check):
                if pc == b+0x8c4 and nxt == b+0x9da:
                    # Non-null result: the separately checked cache reader
                    # writes its full width to the second return word.
                    outgoing=secret-set(range(0x60,0x68))
                else:
                    outgoing=secret
                if nxt==done:
                    boundaries.add(nxt)
                    continue
                if nxt not in body or nxt < entry:
                    raise ValueError(f"unclassified attention exit {nxt-b:#x}")
                old = states.get(nxt)
                if old is None or not outgoing<=old[0] or not targets<=old[1]:
                    states[nxt]=(outgoing.copy(),targets.copy()) if old is None else (outgoing|old[0],targets|old[1])
                    pending.append(nxt)
        assert boundaries == set(panic)|{done}
        return len(states)
    sites=flow(code)
    pc = block(code,b+0x25e,"movd %xmm0,%edi\nmov %r8d,%r14d")
    block(code,pc,"mov %r8d,%esi")
    changed=code.copy()
    # RDI is caller-clobbered and subsequently carries private score bits.
    changed[pc]=code[pc][0],"mov (%rdi),%esi"
    try:
        flow(changed)
    except ValueError as err:
        if "private address" not in str(err):
            raise
    else:
        raise ValueError("accepted private attention load index")
    # A private score comparison may select data but cannot select a branch.
    pc=block(code,b+0x2e3,"ucomiss %xmm0,%xmm1")
    block(code,pc,"seta %sil")
    changed=code.copy()
    changed[pc]=code[pc][0],f"ja {done:x}"
    try:
        flow(changed)
    except ValueError as err:
        if "private branch" not in str(err):
            raise
    else:
        raise ValueError("accepted private attention branch")
    return sites
