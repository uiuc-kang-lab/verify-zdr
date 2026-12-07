"""Check the compiled 261-row gather against Full::at for every private relative offset."""
from check_client_reply import solve
from check_pack_bounds import solver_path
from check_record_address_flow import width
from check_table_values import lift, query
from check_token import Lift, bv
from check_wipe import block


def iteration(body):
    b = min(body)
    m = Lift()
    offset,relative,length = (m.var(name) for name in ("offset","relative","length"))
    i, prior, row = (m.var(name) for name in ("i","prior","row"))
    # Width and scalar occupy whole fields. Each boolean byte is 0 or 1.
    valid_bits = bv(0x010101ffffffffff,64)
    for value in (prior,row):
        m.lines.append(f"(assert (= (bvand {value} {valid_bits}) {value}))")
    m.write("%rsi",relative,64)
    m.write("0x28(%rdi)",offset,64)
    m.write("0x8(%rdi)",length,64)
    block(body,b,"push %rbp\npush %r15\npush %r14\npush %r13\npush %r12\npush %rbx")
    block(body,b+0xa,"movabs $0x100000000000000,%rcx")
    m.write("%rcx",bv(1<<56,64),64)
    lift(m,body,0x14,0x23)
    block(body,b+0x23,"mov 0x20(%rdi),%rdi\nxor %eax,%eax\nlea -0x8(%rsp),%r8\nxor %ebx,%ebx")
    m.write("%rdi",m.var("table"),64)
    m.write("%rbx",i,64)
    m.write("%rax",prior,64)
    m.write("(%rdi,%rbx,8)",row,64)
    pc = b+0x30
    while pc < b+0xd5:
        end,asm = body[pc]
        op,args = asm.split(maxsplit=1)
        if op == "seta":
            eq,lt = m.flags
            m.write(args,f"(ite (or {eq} {lt}) #x00 #x01)",8)
        elif op in ("cmove","cmovne"):
            a,d = args.split(",")
            n = 8*width(d)
            cond = m.flags[0] if op == "cmove" else f"(not {m.flags[0]})"
            m.write(d,f"(ite {cond} {m.read(a,n)} {m.read(d,n)})",n)
        elif op == "movabs":
            a,d = args.split(",")
            m.write(d,m.read(a,64),64)
        else:
            lift(m,body,pc-b,end-b)
        pc = end
    block(body,b+0xd5,f"cmp $0x105,%rbx\njne {b+0x30:x}\npop %rbx\npop %r12\npop %r13\npop %r14\npop %r15\npop %rbp\nret")
    # If live, offset+relative is in [0,261) by Full's descriptor bound.
    select = "(and (bvult relative length) (= i (bvadd offset relative)))"
    return query(m,[f"(= {m.read('%rdi',64)} table)",
                    f"(= {m.read('%rdx',64)} (bvadd offset relative))",
                    f"(= {m.read('%sil',8)} (ite (bvult relative length) #x01 #x00))",
                    f"(= {m.read('%rcx',64)} {bv(1<<56,64)})",
                    f"(= {m.read('%rax',64)} (ite {select} row prior))",
                    f"(= {m.read('%rbx',64)} (bvadd i {bv(1,64)}))"])


def check(body):
    solver = solver_path()
    solve(solver,iteration(body),["sat","unsat"])
    pc = min(body)+0x38
    block(body,pc,"sete %bpl")
    changed = body.copy()
    changed[pc] = body[pc][0],"setne %bpl"
    solve(solver,iteration(changed),["sat","sat"])
