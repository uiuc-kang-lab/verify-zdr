"""Refine the native UTF-8 category cache values before the fixed piece scans."""
from check_client_reply import solve
from check_pack_bounds import solver_path
from check_record_address_flow import width
from check_table_values import lift, query
from check_token import Lift, bv, resize
from check_wipe import block


def classify(body):
    b = min(body)
    m = Lift()
    window = m.var("window",32)
    m.write("%edi",window,32)
    # The only signed conditional moves consume flags from the nearest CMP
    # or TEST. MOV and MOVZX in between preserve those flags.
    pc = b+7
    while pc < b+0xa9:
        end, asm = body[pc]
        op, args = asm.split(maxsplit=1)
        src, dst = args.split(",") if "," in args else (args,args)
        n = 8*width(dst)
        if op == "cmp":
            signed_ge = f"(bvsge {m.read(dst,n)} {m.read(src,n)})"
            lift(m,body,pc-b,end-b)
        elif op == "test":
            m.block(body,pc,end)
        elif op in ("cmovb","cmovs","cmovge"):
            condition = (m.flags[1] if op == "cmovb" else m.sign if op == "cmovs" else signed_ge)
            m.write(dst,f"(ite {condition} {m.read(src,n)} {m.read(dst,n)})",n)
        elif op == "movsbl":
            m.write(dst,f"((_ sign_extend 24) {m.read(src,8)})",32)
        elif op == "seta":
            eq,lt = m.flags
            m.write(dst,f"(ite (or {eq} {lt}) #x00 #x01)",8)
        elif op == "sar":
            m.block(body,pc,end)
        else:
            lift(m,body,pc-b,end-b)
        pc = end
    for i, name in enumerate("abcd"):
        m.lines.append(f"(define-fun {name} () (_ BitVec 32) ((_ zero_extend 24) ((_ extract {8*i+7} {8*i}) window)))")
    def scalar(parts):
        result = bv(0,32)
        for name,mask,shift in parts:
            result = f"(bvor {result} (bvshl (bvand {name} {bv(mask,32)}) {bv(shift,32)}))"
        return result
    two = scalar([("a",31,6),("b",63,0)])
    three = scalar([("a",15,12),("b",63,6),("c",63,0)])
    four = scalar([("a",7,18),("b",63,12),("c",63,6),("d",63,0)])
    cp = (f"(ite (bvult a {bv(128,32)}) a (ite (bvult a {bv(192,32)}) #xffffffff "
          f"(ite (bvult a {bv(224,32)}) {two} (ite (bvult a {bv(240,32)}) {three} {four}))))")
    m.lines.append(f"(define-fun cp () (_ BitVec 32) {cp})")
    length = bv(1,32)
    for threshold in (127,2047,65535):
        length = f"(bvadd {length} (ite (bvugt cp {bv(threshold,32)}) {bv(1,32)} {bv(0,32)}))"
    checks = [f"(= {m.read('%ebx',32)} cp)", f"(= {m.read('%r15',64)} {resize(length,32,64)})"]
    # Calls in check_category_kernels use EBX for cp; their lookups preserve
    # RBX and R15. Identify each returned AL captured before the next call.
    for start,stop,name in ((0xc4,0xc6,"letter"),(0xe1,0xe4,"number"),(0xff,0x129,"space")):
        result = m.var(name,1)
        m.write("%rax",m.var(name+"_return"),64)
        m.write("%al",resize(result,1,8),8)
        lift(m,body,start,stop)
    row = f"(concat {resize('space',1,8)} {resize('number',1,8)} {resize('letter',1,8)} {resize(length,32,8)} cp)"
    checks.append(f"(= {m.read('%rax',64)} {row})")
    return query(m,checks)


def range_node(body):
    b = min(body)
    m = Lift()
    for i, reg in enumerate(("rax","r9","r11","r12","r10","r15","rbp","r8")):
        m.write(f"(%rdi,%{reg},1)",m.var(f"byte{i}",8),8)
    lift(m,body,0x94,0xe5)
    scalar = m.var("scalar",32)
    left, right = (m.var(name,1) for name in ("left","right"))
    m.write("%ebp",scalar,32)
    block(body,b+0xf5,"mov %al,0xf(%rsp)")
    m.write("%al",resize(left,1,8),8)
    m.block(body,b+0xf5,b+0xf9)
    m.write("%al",resize(right,1,8),8)
    # The two recursive calls preserve the computed R13D/R14D endpoints.
    pc = b+0x111
    while pc < b+0x127:
        end,asm = body[pc]
        op,args = asm.split(maxsplit=1)
        if op == "setbe":
            eq,lt = m.flags
            m.write(args,f"(ite (or {eq} {lt}) #x01 #x00)",8)
        elif op == "cmovb":
            src,dst = args.split(",")
            m.write(dst,f"(ite {m.flags[1]} {m.read(src,32)} {m.read(dst,32)})",32)
        else:
            m.block(body,pc,end)
        pc = end
    low = "(concat byte3 byte2 byte1 byte0)"
    high = "(concat byte7 byte6 byte5 byte4)"
    expected = f"(ite (bvult scalar {low}) left (ite (bvule scalar {high}) #b1 right))"
    return query(m,[f"(= {m.read('%eax',32)} {resize(expected,1,32)})"])


def check(code):
    solver = solver_path()
    for name,proof,off,original,mutation in (
        ("14category_cache6search",range_node,0x114,"setbe %cl","sete %cl"),
        ("14category_cache8classify",classify,0x18,"and $0x3f,%edx","and $0x1f,%edx"),
        ("14category_cache8classify",classify,0x10a,"shl $0x30,%rcx","shl $0x28,%rcx")):
        body = code(name)
        solve(solver,proof(body),["sat","unsat"])
        pc = min(body)+off
        block(body,pc,original)
        changed = body.copy()
        changed[pc] = body[pc][0],mutation
        solve(solver,proof(changed),["sat","sat"])
