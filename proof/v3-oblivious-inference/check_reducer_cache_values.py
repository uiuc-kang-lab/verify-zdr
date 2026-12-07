"""Link the native BPE cache to the two actual tokens on each internal edge."""
from check_client_reply import solve
from check_pack_bounds import solver_path
from check_table_values import lift, query
from check_token import Lift
from check_wipe import block


def tables(m):
    m.lines[0] = "(set-logic QF_AUFBV)"
    m.lines.extend("""
(define-sort I () (_ BitVec 64))
(define-sort W () (_ BitVec 32))
(declare-const groups (Array I W))
(declare-const tokens (Array I W))
(declare-fun lookup (W W) I)
(define-fun next ((k I)) I (bvadd k (_ bv1 64)))
(define-fun internal ((a W) (b W)) Bool (and (= a b) (bvult a (_ bv261 32))))
(define-fun oldPair ((k I)) I (lookup (select tokens k) (select tokens (next k))))
""".strip().splitlines())


def prepare(body):
    """An arbitrary emitted prepare iteration materializes the full table answer."""
    m = Lift()
    tables(m)
    m.var("i")
    m.lines.append("(assert (bvult i (_ bv261 64)))")
    for name in ("rowBase","slotBase","tablePtr","frame"):
        m.var(name)
    # Little-endian returned u64 is used as a model pair: rank low, token high.
    # The call actually returns EAX and EDX and the stores below are independent.
    def eq(cell, expr, bits=64):
        m.checks.append(f"(= {m.read(cell,bits)} {expr})")

    b = min(body)
    block(body,b,"""push %rbp
push %r15
push %r14
push %r13
push %r12
push %rbx
sub $0x38,%rsp
mov %rdx,%rbx
mov %rsi,%r14
mov %rdi,0x28(%rsp)
mov (%rsi),%r13d
mov 0x4(%rsi),%esi
lea 0x8(%rdx),%r15
mov $0x1,%r12d
nopl 0x0(%rax)""")
    for reg, value in (("%r14","slotBase"),("%rbx","rowBase"),("%rsp","frame"),
                       ("0x28(%rsp)","tablePtr"),("%r12","(next i)"),
                       ("%r15","(bvadd rowBase (bvadd (_ bv8 64) (bvmul i (_ bv12 64))))")):
        m.write(reg,value,64)
    for operand, expr in (("%esi","(select tokens i)"),("%r13d","(select groups i)"),
                          ("(%r14,%r12,8)","(select groups (next i))"),
                          ("0x4(%r14,%r12,8)","(select tokens (next i))")):
        m.write(operand,expr,32)
    lift(m,body,0x30,0x44)
    eq("%rdi","tablePtr")
    # The independently resolved get wrapper selects the complete pinned table.
    left, right = m.read("%esi",32), m.read("%edx",32)
    m.lines.append(f"(define-fun returned () I (lookup {left} {right}))")
    for reg in ("rax","rcx","rdx","rdi","rsi","r8","r9","r10","r11"):
        m.write("%"+reg,m.var("call_"+reg),64)
    m.flags = None
    m.write("%eax","((_ extract 31 0) returned)",32)
    m.write("%edx","((_ extract 63 32) returned)",32)
    lift(m,body,0x4a,0x6d)
    eq("-0x8(%r15)","((_ extract 31 0) (oldPair i))",32)
    eq("-0x4(%r15)","((_ extract 63 32) (oldPair i))",32)
    eq("(%r15)","(ite (internal (select groups i) (select groups (next i))) #x01 #x00)",8)
    lift(m,body,0x6d,0x80)
    eq("%r15","(bvadd rowBase (bvadd (_ bv8 64) (bvmul (next i) (_ bv12 64))))")
    eq("%r12","(next (next i))")
    eq("%esi","(select tokens (next i))",32)
    eq("%r13d","(select groups (next i))",32)
    for reg, value in (("%r14","slotBase"),("%rbx","rowBase"),("%rsp","frame"),
                       ("0x28(%rsp)","tablePtr")):
        eq(reg,value)
    m.checks.append(f"(= {m.flags[0]} (= i (_ bv260 64)))")
    block(body,b+0x80,f"jne {b+0x30:x}")
    return query(m,m.checks)


def connect(m, pairs, stored):
    """Instantiate the compact/gather contracts at both ends of the emitted edge.

    Compare the *stored SIMD result* directly against lookup of the compacted
    tokens. Discharge this separately from the local mux and loop-index claims.
    Only the two old cache entries that can be read need the induction hypothesis.
    """
    tables(m)
    m.lines.extend("""
(declare-const replacement W)
(declare-const cacheBefore (Array I I))
(declare-const cacheNow (Array I I))
(declare-const flagsNow (Array I (_ BitVec 8)))
(declare-const observed I)
(assert (bvult observed (_ bv261 64)))
(assert (= (select groups (_ bv261 64)) (_ bv261 32)))
(define-fun shifted ((j I)) Bool (and (bvult j (_ bv261 64)) (bvugt j p)))
(define-fun groupAt ((j I)) W (select groups (ite (shifted j) (next j) j)))
(define-fun tokenAt ((j I)) W
  (ite (and (= j p) (bvult j (_ bv261 64))) replacement
       (select tokens (ite (shifted j) (next j) j))))
(define-fun gather ((j I)) W (ite (bvult j (_ bv262 64)) (tokenAt j) (_ bv0 32)))
(define-fun expected ((j I)) I (lookup (tokenAt j) (tokenAt (next j))))
(define-fun active ((j I)) Bool (internal (groupAt j) (groupAt (next j))))
(define-fun flag ((j I)) (_ BitVec 8) (ite (active j) #x01 #x00))
(define-fun oldReady ((j I)) Bool
  (=> (internal (select groups j) (select groups (next j)))
      (= (select cacheBefore j) (oldPair j))))
(define-fun following () I (ite (bvult i (_ bv260 64)) (next i) (_ bv260 64)))
(assert (oldReady i))
(assert (oldReady following))
(assert (= (select cacheNow i) (select cacheBefore i)))
(assert (= (select cacheNow following) (select cacheBefore following)))
(assert (= g (groupAt i)))
(assert (= h (groupAt (next i))))
(define-fun leftNeighbor () I (ite (= p (_ bv0 64)) p (bvsub p (_ bv1 64))))
""".strip().splitlines())
    origins = {"current":"(select cacheNow i)", "shifted":"(select cacheNow following)",
               "left":"(lookup (gather leftNeighbor) (gather p))",
               "right":"(lookup (gather p) (gather (next p)))"}
    for name, (rank,token) in pairs.items():
        m.lines.append(f"(assert (= (concat {token} {rank}) {origins[name]}))")
    rank, token = stored
    internal = m.read("0x8(%rax)",8)
    m.lines.extend([
        f"(define-fun cacheAfter () (Array I I) (store cacheNow i (concat {token} {rank})))",
        f"(define-fun flagsAfter () (Array I (_ BitVec 8)) (store flagsNow i {internal}))",
        # Below the cursor the pairs refer to compacted tokens. The suffix
        # still holds the preceding round's pairs, including the clamped tail.
        "(assert (=> (bvult observed i) (and (= (select flagsNow observed) (flag observed)) "
        "(=> (active observed) (= (select cacheNow observed) (expected observed))))))",
        "(assert (=> (bvuge observed i) (= (select cacheNow observed) (select cacheBefore observed))))",
    ])
    m.checks = [
        "(=> (bvult observed (next i)) (and (= (select flagsAfter observed) (flag observed)) "
        "(=> (active observed) (= (select cacheAfter observed) (expected observed)))))",
        "(=> (bvuge observed (next i)) (= (select cacheAfter observed) (select cacheBefore observed)))",
    ]


def check_cache(body, refresh_step):
    def refreshed(candidate):
        return refresh_step(candidate, connected=True)

    for proof, changes in (
        (prepare, ((0x42,"mov %r13d,%edx"),(0x66,"mov %eax,-0x4(%r15)"))),
        (refreshed, ((0x1ed,"cmp $0x104,%esi"), (0x21a,"movdqa %xmm1,%xmm5"),
                     (0x22a,"movdqa %xmm0,%xmm2"))),
    ):
        solve(solver_path(),proof(body),["sat","unsat"])
        for offset, mutation in changes:
            changed = body.copy()
            pc = min(body)+offset
            changed[pc] = changed[pc][0],mutation
            solve(solver_path(),proof(changed),["sat","sat"])
