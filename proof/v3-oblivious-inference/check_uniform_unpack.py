"""Linked fixed-capacity unpack on x86, after successful authenticated decryption.

Assume the enrolled public packet kind/capacity, a complete initialized input,
disjoint valid addresses, and a zero-initialized destination of at least payload
capacity. The claim covers architectural branches and memory addresses through
the unpack return, including refused logical lengths, header values and padding.
Crypto internals, callers' subsequent treatment of Some/None, wall clocks,
faults and microarchitectural effects lie outside this routine.
"""
import re

from check_bpe_tables_native import indirect_target
from check_cache import instructions
from check_client_reply import solve
from check_pack_bounds import solver_path
from check_record_address_flow import width
from check_token import Lift, bv
from check_wipe import block


def lift(m, body, first, limit):
    pc = min(body) + first
    while pc < min(body) + limit:
        end, asm = body[pc]
        op, args = asm.split(maxsplit=1)
        operands = re.split(r",(?![^()]*\))",args)
        src, dst = operands[0], operands[-1]
        if op in ("cmp","cmpb","test"):
            n = 8 if op == "cmpb" else 8*width(next(x for x in reversed(operands) if x.startswith("%")))
            a, b = m.read(src,n), m.read(dst,n)
            m.flags = ((f"(= (bvand {a} {b}) {bv(0,n)})","false") if op == "test"
                       else (f"(= {b} {a})", f"(bvult {b} {a})"))
        elif op in ("setbe","setae","setb","sete"):
            z,c = m.flags
            cond = {"setbe":f"(or {c} {z})","setae":f"(not {c})","setb":c,"sete":z}[op]
            m.write(dst,f"(ite {cond} #x01 #x00)",8)
        else:
            m.block(body,pc,end)
        pc = end
    assert pc == min(body)+limit


def query(m, checks):
    return "\n".join(m.lines + ["(check-sat)", f"(assert (not (and {' '.join(checks)})))", "(check-sat)"])


def padding_step(body):
    m = Lift()
    m.write("%al",m.var("previous",8),8)
    m.write("%rcx",m.var("i"),64)
    m.write("%rdx",m.var("length"),64)
    m.write("%rsi",m.var("capacity"),64)
    m.write("(%rdi,%rcx,1)",m.var("byte",8),8)
    m.lines.append("(assert (bvult i capacity))")
    lift(m,body,0x10,0x36)
    want = "(bvand previous (ite (or (bvult i length) (= byte #x00)) #x01 #x00))"
    return query(m,[f"(= {m.read('%al',8)} {want})", f"(= {m.read('%rcx',64)} (bvadd i {bv(1,64)}))",
                    f"(= {m.flags[0]} (= (bvadd i {bv(1,64)}) capacity))"])


def copy_step(body):
    m = Lift()
    for reg,name in (("%rax","i"),("%r8","length"),("%rsi","capacity"),("%rcx","dest_len")):
        m.write(reg,m.var(name),64)
    m.write("%r9b",m.var("accepted",8),8)
    m.write("(%rdi,%rax,1)",m.var("byte",8),8)
    m.lines += ["(assert (or (= accepted #x00) (= accepted #x01)))",
                "(assert (and (bvult i capacity) (bvule capacity dest_len)))"]
    lift(m,body,0x10,0x25)
    checks = [f"(not {m.flags[0]})"]  # destination bound branch cannot fire
    lift(m,body,0x27,0x3b)
    want = "(ite (and (= accepted #x01) (bvult i length)) byte #x00)"
    checks += [f"(= {m.read('(%rdx,%rax,1)',8)} {want})", f"(= {m.read('%rax',64)} (bvadd i {bv(1,64)}))",
               f"(= {m.flags[0]} (= (bvadd i {bv(1,64)}) capacity))"]
    return query(m,checks)


def header_value(body, response):
    m = Lift()
    m.write("%rcx",m.var("length"),64)
    m.write("%rdx",m.var("capacity"),64)
    m.write("(%rsi)",m.var("tag",8),8)
    if response:
        m.write("0x1(%rdi)",m.var("expected_id"),64)
        m.write("0x1(%rsi)",m.var("id"),64)
        m.write("0x9(%rsi)",m.var("status",8),8)
        lift(m,body,0x1b,0x5e)
        spec = f"""(and (bvule length capacity) (bvuge length {bv(10,64)}) (= tag #x02)
                       (= id expected_id) (bvult status #x04)
                       (or (= status #x00) (= length {bv(10,64)})))"""
    else:
        lift(m,body,0x65,0x7c)
        spec = f"(and (bvule length capacity) (bvuge length {bv(9,64)}) (= tag #x01))"
    return query(m,[f"(= {m.read('%al',8)} (ite {spec} #x01 #x00))"])


def check_layout(pad, copy, header):
    p, c, h = map(min,(pad,copy,header))
    # One ascending public index. The red-zone byte is distinct from both
    # public arrays. The public destination check also remains in the loop.
    block(pad,p,f"""mov $0x1,%al
test %rsi,%rsi
je {p+0x38:x}
xor %ecx,%ecx
lea -0x1(%rsp),%r8
xchg %ax,%ax
movzbl (%rdi,%rcx,1),%r9d
mov %r9b,-0x1(%rsp)
cmp %rdx,%rcx
setb %r9b
cmpb $0x0,-0x1(%rsp)
sete %r10b
or %r9b,%r10b
and %r10b,%al
inc %rcx
cmp %rcx,%rsi
jne {p+0x10:x}
ret""")
    block(copy,c,f"""push %rax
test %rsi,%rsi
je {c+0x3d:x}
xor %eax,%eax
lea 0x7(%rsp),%r10
nopl (%rax)
cmp %r8,%rax
setb %r11b
and %r9b,%r11b
neg %r11b
mov %r11b,0x7(%rsp)
cmp %rax,%rcx
je {c+0x3f:x}
movzbl 0x7(%rsp),%r11d
and (%rdi,%rax,1),%r11b
mov %r11b,(%rdx,%rax,1)
inc %rax
cmp %rax,%rsi
jne {c+0x10:x}
pop %rax
ret""")
    # The enum discriminant and array width are public. For each kind,
    # one fixed offset per header field, also when n is zero or too large.
    block(header,h,f"""push %rax
cmpb $0x1,(%rdi)
jne {h+0x60:x}
cmp $0x2,%rdx
jb {h+0x7e:x}
mov %rdx,%rax
cmp $0x9,%rdx
jb {h+0x83:x}
je {h+0xaa:x}
cmp %rdx,%rcx
setbe %dl
mov 0x1(%rsi),%r8
movzbl 0x9(%rsi),%eax
cmpb $0x2,(%rsi)
sete %sil
cmp $0x4,%al
setb %r9b
test %al,%al
sete %r10b
cmp $0xa,%rcx
setae %cl
sete %al
or %r10b,%al
cmp 0x1(%rdi),%r8
sete %dil
and %sil,%dil
and %r9b,%cl
and %dil,%cl
and %dl,%al
and %cl,%al
pop %rcx
ret
test %rdx,%rdx
je {h+0x99:x}
cmp %rdx,%rcx
setbe %dl
cmp $0x9,%rcx
setae %al
cmpb $0x1,(%rsi)
sete %cl
and %dl,%al
and %cl,%al
pop %rcx
ret""")

def check_scans(pad, copy, header):
    check_layout(pad,copy,header)
    for changing_pad, offset, op in ((True,0x10,"movzbl (%rdi,%rdx,1),%r9d"),
                                     (False,0x31,"mov %r11b,(%rdx,%r8,1)")):
        # Both altered addresses use the secret encoded length as the index.
        # The value equations alone treat each loaded byte as arbitrary.
        body = pad if changing_pad else copy
        pc = min(body)+offset
        changed = body.copy()
        changed[pc] = body[pc][0],op
        try:
            check_layout(changed if changing_pad else pad, copy if changing_pad else changed, header)
        except ValueError as error:
            if "different instruction:" not in str(error):
                raise
        else:
            raise AssertionError("accepted an access indexed by logical length")
    solver = solver_path()
    for body, proof, offset, replacement in (
            (pad,padding_step,0x1d,"sete %r9b"),
            (copy,copy_step,0x13,"sete %r11b"),
            (header,lambda body:header_value(body,True),0x49,"cmp 0x1(%rsi),%r8"),
            (header,lambda body:header_value(body,False),0x72,"cmpb $0x2,(%rsi)")):
        solve(solver,proof(body),["sat","unsat"])
        changed = body.copy()
        pc = min(body)+offset
        changed[pc] = body[pc][0],replacement
        solve(solver,proof(changed),["sat","sat"])


def check_unpack(image):
    def routine(suffix, kind="t"):
        return instructions(image.path,suffix,kind)

    pad = routine("10operations13padding_valid")
    copy = routine("10operations12copy_payload")
    header = routine("10operations18fixed_header_valid")
    check_scans(pad,copy,header)
    body = routine("10operations6unpack","T")
    b = min(body)
    # Every guard before the codec reads the public frame width. The u32
    # length is zero-extended after the byte swap, then passed only as data.
    block(body,b,f"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
push %rax
cmp $0x1,%rcx
je {b+0x9c:x}
mov %rcx,%r15
test %rcx,%rcx
je {b+0xb3:x}
cmp $0x2,%r15
jbe {b+0xc4:x}
cmp $0x3,%r15
je {b+0xdb:x}
mov %r9,%rbx
mov %r8,%r14
mov %rdx,%r12
mov (%rdx),%r13d
bswap %r13d
add $0xfffffffffffffffc,%r15
add $0x4,%r12
mov %r12,%rsi
mov %r15,%rdx
mov %r13,%rcx
call {min(header):x}
mov %eax,%ebp
mov %r12,%rdi
mov %r15,%rsi
mov %r13,%rdx
call {min(pad):x}
and %bpl,%al
movzbl %al,%ebp
mov %r12,%rdi
mov %r15,%rsi
mov %r14,%rdx
mov %rbx,%rcx
mov %r13,%r8
mov %ebp,%r9d
call {min(copy):x}
mov %rbp,%rax
mov %r13,%rdx
add $0x8,%rsp
pop %rbx
pop %r12
pop %r13
pop %r14
pop %r15
pop %rbp
ret""")
    def caller(*parts):
        name, = (name for name in image.names.values() if all(part in name for part in parts))
        return routine(name)

    open_symbols = [name for name in image.names.values()
                    if "10operations4open" in name and "5noise10Primitives" in name]
    if image.path.name == "nitro-client" and not open_symbols:
        receiver = caller("14PaddedAwaiting","16read_and_deliver","11ReceiptHash")
        check_inlined_open(image, receiver, b)
        return
    opening = caller("10operations4open","5noise10Primitives")
    o = min(opening)
    assert "10Primitives4open" in image.names[indirect_target(image,opening[o+0x134])]
    block(opening,o+0x13a,f"""add $0x20,%rsp
test $0x1,%al
je {o+0x18b:x}
cmp %rbp,%rdx
jne {o+0x1b7:x}
mov 0x18(%rsp),%rdi
mov %r12d,%esi
mov 0x10(%rsp),%rbx
mov %rbx,%rdx
mov %rbp,%rcx
mov %r14,%r8
mov 0x70(%rsp),%r9""")
    assert indirect_target(image,opening[o+0x162]) == b

    if image.path.name == "nitro-service":
        receiver = caller("6scoped5scopeNCINvNt","16supervised_model8exchange","13nitro_service3run")
        r = min(receiver)
        end, asm = receiver[r+0x3c6]
        displacement, = re.fullmatch(r"lea (-?0x[0-9a-f]+)\(%rip\),%rsi", asm).groups()
        assert image.data(".rodata",end+int(displacement,16),1) == b"\0"  # Kind::Request
        slot = 0x3ec
    else:
        assert image.path.name in ("nitro-client", "nitro-framed-client")
        receiver = caller("14PaddedAwaiting","16read_and_deliver","11ReceiptHash")
        r = min(receiver)
        # Bind the layout to the actual operations::open call in this receiver.
        # The framed sender changes its terminal output routine independently.
        slot, = (pc-r for pc, (_,op) in receiver.items() if op == f"call {o:x}")
        marker, reg = {0x152:(0x107,"r15"), 0x150:(0x100,"r12")}[slot]
        block(receiver,r+marker,f"""mov %{reg},0x149(%rsp)
movb $0x1,0x148(%rsp)
sub $0x8,%rsp
lea 0x150(%rsp),%rsi""")  # Kind::Response(id)
    block(receiver,r+slot,f"call {o:x}")

def check_inlined_open(image, receiver, unpack):
    # The uniform-exchange build inlines operations::open into read_and_deliver.
    # Only authenticated decryption of exactly the public plaintext width
    # reaches unpack. The same plaintext buffer and capacity feed both calls.
    from check_timed_poll import dominates
    r = min(receiver)
    block(receiver,r+0xfb,"""mov %rbx,0x159(%rsp)
movb $0x1,0x158(%rsp)
mov 0x1b0(%rsp),%r13""")
    block(receiver,r+0x1df,"""mov %r9,%r14
push %r13
push %r12
push %rbp""")
    assert "10Primitives4open" in image.names[indirect_target(image,receiver[r+0x1e7])]
    block(receiver,r+0x1ed,f"""add $0x20,%rsp
test $0x1,%al
je {r+0x423:x}
cmp %r13,%rdx
jne {r+0x43a:x}
lea 0x158(%rsp),%rdi
mov 0x10(%rsp),%rsi
mov %r12,%rdx
mov %r13,%rcx
mov 0x1b8(%rsp),%r8
mov %rbx,%r9""")
    assert indirect_target(image,receiver[r+0x220]) == unpack
    for a, b in ((0xfb,0x103),(0x103,0x10b),(0x1e7,0x1ed),(0x1f3,0x1f9),(0x1fc,0x202)):
        dominates(receiver,r+0x220,(r+a,r+b))
