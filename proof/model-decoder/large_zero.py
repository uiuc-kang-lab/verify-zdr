"""Symbolic execution of musl's linked large zero paths, in natural address coordinates."""
import struct

PC = 0xb8d3b0
LOOPS = {"simd": 232, "zva": 192}
TAILS = {"simd": 248, "zva": 208}
END = 1 << 64


def add(a, b):
    return f"(+ {a} {b})"


def sub(a, b):
    return f"(- {a} {b})"


def eq(a, b):
    return f"(= {a} {b})"


def align(a, width):
    return sub(a, f"(mod {a} {width})")


def sext(x, bits):
    return x - (1 << bits) if x >> (bits-1) else x


def conjunction(terms):
    return "(and " + " ".join(terms) + ")" if terms else "true"


class Machine:
    """All modified registers in this leaf are caller-saved. RET must still use LR."""
    def __init__(self, code):
        self.code = code
        self.reg = {0: "d", 1: "0", 2: "n"}
        self.zero = set()
        self.flags = {}
        self.writes = []
        self.bounds = []
        self.path = []
        self.visited = set()
        self.dc_ops = []
        self.returned = False

    def address(self, p, length):
        self.bounds.extend((f"(<= 0 {p})", f"(<= (+ {p} {length}) {END})"))
        self.writes.append((p, length))

    def assign(self, register, value, *, can_wrap=False):
        if register > 5:
            raise ValueError("unmodeled register write")
        if not can_wrap:
            self.bounds.extend((f"(<= 0 {value})", f"(< {value} {END})"))
        self.reg[register] = value

    def step(self, pc, take=None):
        op, = struct.unpack_from("<I", self.code, pc)
        self.visited.add(pc)
        d, n, m = op & 31, (op >> 5) & 31, (op >> 16) & 31
        relative = sext((op >> 5) & 0x7ffff, 19)*4
        advance = pc + 4
        if op == 0x4e010c20:  # DUP V0.16B,W1: input byte is zero
            if self.reg[1] != "0":
                raise ValueError("required zero fill")
            self.zero.add(0)
        elif op & 0xffe0fc00 in (0x8b000000, 0xcb000000):
            arithmetic = add if op >> 24 == 0x8b else sub
            self.assign(d, arithmetic(self.reg[n], self.reg[m]))
        elif op & 0xffc00000 in (0x91000000, 0xd1000000, 0xf1000000):
            imm = (op >> 10) & 4095
            left = self.reg[n]
            if op >> 24 == 0xf1:  # CMP/SUBS Xn,#imm
                self.flags = {"eq": eq(left, imm), "hi": f"(> {left} {imm})",
                              "hs": f"(>= {left} {imm})"}
            if d != 31:
                val = add(left, imm) if op >> 24 == 0x91 else sub(left, imm)
                # When the last SUBS borrows, X2 wraps. It has no later
                # read on exit; the unsigned branch depends on the old value.
                self.assign(d, val, can_wrap=op >> 24 == 0xf1)
        elif op & 0xff000010 == 0x54000000:
            cond = op & 15
            if cond == 1:
                test = f"(not {self.flags['eq']})"
            else:
                test = self.flags[{0: "eq", 2: "hs", 8: "hi"}[cond]]
            if take is None:
                raise ValueError("unspecified native conditional")
            self.path.append(test if take else f"(not {test})")
            if take:
                advance = pc + relative
        elif op == 0x7a402820:  # CCMP W1,#0,#0,HS
            self.flags = {"eq": f"(and {self.flags['hs']} (= {self.reg[1]} 0))"}
        elif op == 0x12001c21:
            self.assign(1, f"(mod {self.reg[1]} 256)")
        elif op & 0xfffffc00 in (0x927cec00, 0x927ae400):  # AND Xd,Xn,#-16/-64
            self.assign(d, align(self.reg[n], 16 if op & 0xfffffc00 == 0x927cec00 else 64))
        elif op == 0xd53b00e5:  # MRS X5,DCZID_EL0
            self.assign(5, "idreg")
        elif op & 0xfffffc00 == 0x92401000:  # AND Xd,Xn,#31
            self.assign(d, f"(mod {self.reg[n]} 32)")
        elif op & 0xffc00000 == 0x3d800000:  # STR Qt,[Xn,#16*imm]
            if d not in self.zero:
                raise ValueError("stored vector is uninitialized")
            self.address(add(self.reg[n],16*((op >> 10) & 4095)),16)
        elif op & 0xff400000 == 0xad000000:  # STP Qt,Qt2,[Xn,#imm]/pre-index
            if d not in self.zero or ((op >> 10) & 31) not in self.zero:
                raise ValueError("stored vector pair is uninitialized")
            ptr = add(self.reg[n],16*sext((op >> 15) & 127,7))
            self.address(ptr,32)
            if (op >> 23) & 1:
                self.assign(n,ptr)
        elif op & 0xffffffe0 == 0xd50b7420:  # DC ZVA,Xt
            ptr = self.reg[d]
            self.dc_ops.append(ptr)
            self.address(align(ptr,64),64)
        elif op == 0xd503201f:  # NOP
            pass
        elif op == 0xd65f03c0:
            self.returned = True
        else:
            raise ValueError(f"unmodeled musl instruction {op:#x} at {PC+pc:#x}")
        return advance

    def run(self, pc, stop, branches):
        seen = set()
        while not self.returned and pc != stop:
            if pc in seen or not 0 <= pc < len(self.code):
                raise ValueError("unexpected native control transfer")
            seen.add(pc)
            pc = self.step(pc,branches.get(pc))
        return pc


def query_set(code, label, *, before_probe=False):
    start, tail = LOOPS[label], TAILS[label]
    # The original TBs enter the large path (>96) then select DC ZVA iff
    # memset receives zero, size >=160, and the reported low five bits equal 4.
    head = Machine(code)
    if before_probe and label != "simd":
        raise ValueError("the short large-fill route only uses SIMD")
    if head.run(0, start, {12: True, 148: before_probe, 164: label == "simd"}) != start:
        raise ValueError("missing large-loop entry")
    route = "(= (mod idreg 32) 4)"
    if label == "simd":
        route = "(and (>= n 160) (not " + route + "))"
    else:
        route = "(and (>= n 160) " + route + ")"
    if before_probe:
        route = "(and (> n 96) (< n 160))"
    body = Machine(code)
    body.reg = head.reg.copy()
    body.reg[2] = "rem"
    body.reg[3] = "cur"
    body.zero = set(head.zero)
    branch_pc = start + 12
    body.run(start,branch_pc,{})
    if branch_pc + 4 != tail or body.step(branch_pc,True) != start:
        raise ValueError("native back edge does not return to the loop")
    finish = Machine(code)
    finish.reg = {0: "d", 4: head.reg[4]}
    finish.zero = set(head.zero)
    finish.run(tail,None,{})
    if not finish.returned or finish.reg[0] != "d" or head.reg[0] != "d" or body.reg[0] != "d":
        raise ValueError("memset does not return its original destination")
    if label == "simd":
        offset = "(- 16 (mod d 16))"
        prefix_end = "16"
    else:
        offset = "(- 64 (mod d 64))"
        prefix_end = "(- 64 (mod d 16))"
    # The body runs once even on its final, borrowing subtraction. The number
    # of iterations is ceil(initial remaining / 64) in the proof arithmetic.
    # Compute it from the required alignment, independently of the decoded
    # setup, so a changed alignment must also satisfy the head/body induction.
    k = ("(div (- (+ n (mod d 16)) 17) 64)" if label == "simd" else
         "(div (- (+ n (mod d 64)) 65) 64)")
    # The loop counter at the next taken iteration is known positive and its
    # native subtraction has no borrow. The final subtraction is unrestricted.
    defs = f"""
(define-fun k () Int {k})
(define-fun start () Int {offset})
(define-fun prefix () Int {prefix_end})
(define-fun cur () Int (+ {head.reg[3]} (* 64 i)))
(define-fun rem () Int (- {head.reg[2]} (* 64 i)))
(define-fun active () Bool (and (<= 0 i) (< i k)))
(define-fun j () Int (div (- a start) 64))
"""
    def inside(writes, pos):
        return "(or " + " ".join(f"(and (<= {p} {pos}) (< {pos} (+ {p} {w})))"
                                    for p,w in writes) + ")"
    def in_range(lo,hi):
        return f"(and (<= {lo} a) (< a {hi}))"
    allpc = head.visited | body.visited | finish.visited
    cuts = {
        "route": eq(conjunction(head.path),route),
        "header-safe": conjunction([*head.bounds, "(> k 0)"]),
        "header-write": eq(inside(head.writes,"(+ d a)"),in_range("0","prefix")),
        "body-and-back-edge": f"(=> active {conjunction([*body.bounds, '(> rem 0)', f'(< rem {END})', eq(body.reg[3],'(+ cur 64)'), eq(body.reg[2],'(- rem 64)'), eq(body.path[0],'(< (+ i 1) k)')])})",
        "body-write": f"(=> active {eq(inside(body.writes,'(+ d a)'),in_range('(+ start (* 64 i))','(+ start (* 64 i) 64)'))})",
        "native-zva-capability": f"(=> (and active {route}) " + conjunction(
            ["true", *(f"(and (= (mod {p} 64) 0) (= (mod idreg 32) 4))" for p in body.dc_ops)]) + ")",
        "tail": conjunction([*finish.bounds,eq(inside(finish.writes,"(+ d a)"),in_range("(- n 64)","n"))]),
        "range-and-termination": f"(=> active (and (<= 0 (+ start (* 64 i))) (<= (+ start (* 64 i) 64) n) (<= 0 prefix n)))",
        "covers-each-byte": f"(=> {in_range('0','n')} (or (< a prefix) (and (<= 0 j) (< j k) (<= (+ start (* 64 j)) a) (< a (+ start (* 64 j) 64))) (<= (- n 64) a)))",
    }
    return defs, cuts, allpc
