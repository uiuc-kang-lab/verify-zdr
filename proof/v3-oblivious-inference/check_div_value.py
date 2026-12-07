"""Check native division value cuts on arbitrary binary32 bit patterns."""
import argparse
from pathlib import Path
import re
import subprocess

from check_binary32_div import schedule
from check_rounds import width
from check_sqrt import disassemble
from check_token import Lift, bv, resize
from check_wipe import block


def word(value):
    return bv(value, 32)


def flag(test):
    return f"(ite {test} #x00000001 #x00000000)"


def msb(value):
    result = word(0)
    for bit in range(1, 32):
        result = f"(ite (= ((_ extract {bit} {bit}) {value}) #b1) {word(bit)} {result})"
    return result


class Divider(Lift):
    def run(self, code, begin, end):
        pc = begin
        while pc != end:
            pc, asm = code[pc]
            op, _, args = asm.partition(" ")
            operands = re.split(r",(?![^()]*\))", args)
            src, dst = operands[0], operands[-1]
            if op == "data16":
                continue  # The schedule checker recognizes the alignment NOP.
            n = next(8 * width(i) for i in reversed(operands) if i.startswith("%"))
            a, b = self.read(src, n), self.read(dst, n)
            zero = bv(0, n)
            if op in ("test", "cmp"):
                if op == "test":
                    b, a = f"(bvand {b} {a})", zero
                self.flags = {"e": f"(= {b} {a})", "b": f"(bvult {b} {a})",
                              "l": f"(bvslt {b} {a})", "g": f"(bvsgt {b} {a})",
                              "a": f"(bvugt {b} {a})"}
                for new, old in (("ne", "e"), ("ae", "b"), ("ge", "l")):
                    self.flags[new] = f"(not {self.flags[old]})"
                continue
            if op.startswith("set"):
                val = f"(ite {self.flags[op[3:]]} #x01 #x00)"
            elif op == "cmovl":
                val = f"(ite {self.flags['l']} {a} {b})"
            elif op == "lea":
                addr = re.fullmatch(r"(-?0x[0-9a-f]+)?\((%\w+)(?:,(%\w+),([12]))?\)", src)
                base = self.read(addr[2], n)
                offset = bv(int(addr[1] or "0", 0), n)
                if addr[3]:
                    offset = f"(bvmul {self.read(addr[3],n)} {bv(int(addr[4]),n)})"
                val = f"(bvadd {base} {offset})"
            elif op in ("mov", "movzbl"):
                val = a if op == "mov" else resize(self.read(src, 8), 8, 32)
            elif op == "bsr":
                self.checks.append(f"(distinct {a} {zero})")
                val = msb(a)
            elif op in ("shl", "shr"):
                count = f"(bvand {a} {bv(n-1,n)})"
                val = f"({'bvshl' if op=='shl' else 'bvlshr'} {b} {count})"
            elif op in ("adc", "sbb"):
                add = "bvadd" if op == "adc" else "bvsub"
                val = f"({add} ({add} {b} {a}) {flag(self.flags['b'])})"
            elif op in ("neg", "not"):
                val = f"(bv{op} {b})"
            elif op == "dec":
                val = f"(bvsub {b} {bv(1,n)})"
            elif op in ("sub", "add", "or", "and", "xor"):
                val = f"(bv{op} {b} {a})"
            else:
                raise ValueError(asm)
            if op not in ("mov", "movzbl", "lea", "cmovl", "not") and not op.startswith("set"):
                self.flags = None
            self.write(dst, val, n)

    def expect(self, location, expression):
        self.checks.append(f"(= {self.read(location,32)} {expression})")

    def verify(self, z3, label):
        script = self.lines + ["(check-sat)", "(assert (not (and " + " ".join(self.checks) + ")))",
                               "(check-sat)"]
        result = subprocess.run([z3, "-in"], input="\n".join(script), text=True,
                                capture_output=True, check=True)
        if result.stdout.splitlines() != ["sat", "unsat"]:
            raise ValueError(f"{label}: {result.stdout}")
        self.checks.clear()
        print(label, flush=True)


def normalize(m, name, operand):
    # Determine the shift by the interval containing the raw significand.
    def define(suffix, expr):
        sym = name + suffix
        m.lines.append(f"(define-fun {sym} () (_ BitVec 32) {expr})")
        return sym
    mag = define("mag", f"(bvand {operand} #x7fffffff)")
    exp = define("exp", f"(bvlshr {mag} {word(23)})")
    frac = define("frac", f"(bvand {mag} #x007fffff)")
    raw = define("raw", f"(ite (and (= {exp} {word(0)}) (distinct {frac} {word(0)})) "
                        f"{frac} (bvor #x00800000 {frac}))")
    shift = word(0)
    for k in range(1, 24):
        shift = f"(ite (bvult {raw} {word(1 << (24-k))}) {word(k)} {shift})"
    shift = define("shift", shift)
    mant = define("mant", f"(bvshl {raw} {shift})")
    unbiased = define("adjusted", f"(bvsub (ite (= {exp} {word(0)}) {word(1)} {exp}) {shift})")
    m.checks.append(f"(= (bvlshr {mant} {shift}) {raw})")
    return mag, mant, unbiased


def check(binary, z3):
    schedule(binary)
    start, _, native = disassemble(binary, "v3_div_bits")
    code = {pc-start: (end-start, " ".join(asm.split(" <")[0].split()))
            for pc, (end, asm) in native.items()}
    if block(code, 0, "push %rbp\npush %r15\npush %r14\npush %r13\npush %r12\npush %rbx") != 10:
        raise ValueError("wrong argument entry")
    block(code, 0x2df, "pop %rbx\npop %r12\npop %r13\npop %r14\npop %r15\npop %rbp\nret")
    m = Divider()
    a, b = m.var("a", 32), m.var("b", 32)
    m.write("%edi", a, 32)
    m.write("%esi", b, 32)
    x, num, ex = normalize(m, "x", a)
    y, den, ey = normalize(m, "y", b)
    below = f"(bvult {num} {den})"
    m.run(code, 10, 0xe0)
    m.expect("%r11d", word(1))
    m.expect("%r9d", num)
    m.expect("%r10d", den)
    m.expect("%ebx", f"(bvsub (ite {below} (bvadd {num} {num}) {num}) {den})")
    for mant in (num, den):
        m.checks.append(f"(and (bvuge {mant} #x00800000) (bvult {mant} #x01000000))")
    m.verify(z3, "normalization and initial quotient")

    # At any iteration, only the previous quotient, remainder, public
    # countdown and scratch differ from the entry. The checked loop body
    # overwrites its other temporaries before reading them.
    q, r = m.var("prevq", 32), m.var("prevr", 32)
    m.write("%r11d", q, 32)
    m.write("%ebx", r, 32)
    m.write("%ecx", m.var("count", 32), 32)
    m.lines += [f"(assert (and (bvult {r} {den}) (bvult {q} #x00800000)))"]
    m.run(code, 0xe0, 0x106)
    double = f"(bvadd {r} {r})"
    bit = flag(f"(bvuge {double} {den})")
    quotient = f"(bvadd (bvadd {q} {q}) {bit})"
    remainder = f"(ite (bvult {double} {den}) {double} (bvsub {double} {den}))"
    m.expect("%r11d", quotient)
    m.expect("%ebx", remainder)
    m.run(code, 0x108, 0x13f)
    exponent = f"(bvsub (bvadd (bvsub {ex} {ey}) {word(127)}) {flag(below)})"
    m.checks.append(f"(and (bvsge {exponent} {word(-512)}) (bvsle {exponent} {word(512)}))")
    m.expect("%ebp", exponent)
    m.expect("%r8d", f"(bvsub {exponent} {word(127)})")
    sign = f"(bvand (bvxor {a} {b}) #x80000000)"
    m.expect("%r9d", sign)
    m.expect("%edi", x)
    m.expect("%edx", y)
    m.expect("%r12d", a)
    m.expect("%esi", b)
    m.expect("%r10d", den)
    m.expect("%r11d", quotient)
    m.expect("%ebx", remainder)
    m.checks.append(f"(= {m.read('%cl',8)} ((_ extract 7 0) {bit}))")
    m.verify(z3, "quotient step, exponent, sign and final quotient parity")

    # Generalize at the packing cut. Use arbitrary normalized quotient and
    # residual; parity can be read from the final quotient itself.
    m = Divider()
    for v in ("a", "b", "q", "r", "d", "e"):
        m.var(v, 32)
    m.lines += ["(assert (and (bvsge e #xfffffe00) (bvsle e #x00000200)"
                " (bvuge q #x00800000) (bvult q #x01000000)"
                " (bvuge d #x00800000) (bvult d #x01000000) (bvult r d)))"]
    x, y = "(bvand a #x7fffffff)", "(bvand b #x7fffffff)"
    for reg, value in (("%edi", x), ("%edx", y), ("%esi", "b"), ("%r12d", "a"),
                       ("%r11d", "q"), ("%ebx", "r"), ("%r10d", "d"), ("%ebp", "e"),
                       ("%r9d", sign), ("%r8d", "(bvsub e #x0000007f)")):
        m.write(reg, value, 32)
    m.write("%cl", "((_ zero_extend 7) ((_ extract 0 0) q))", 8)
    m.run(code, 0x13f, 0x2df)
    # For subnormal unit 2^k use bit k-1 as guard and the lower bits
    # plus the remainder as sticky. This also handles a carry to min normal.
    tiny = word(0)
    for k in range(1, 25):
        guard = f"(= ((_ extract {k-1} {k-1}) q) #b1)"
        sticky = f"(distinct (bvand q {word((1 << (k-1))-1)}) {word(0)})"
        odd = f"(= ((_ extract {k} {k}) q) #b1)"
        inc = flag(f"(and {guard} (or {sticky} (distinct r {word(0)}) {odd}))")
        tiny = f"(ite (= e {word(1-k)}) (bvadd (bvlshr q {word(k)}) {inc}) {tiny})"
    twice = "(bvadd r r)"
    inc = flag(f"(or (bvugt {twice} d) (and (= {twice} d) (= ((_ extract 0 0) q) #b1)))")
    mag = f"(bvadd (bvshl e {word(23)}) (bvadd (bvsub q #x00800000) {inc}))"
    finite = f"(ite (bvsge e {word(255)}) #x7f800000 (ite (bvsgt e {word(0)}) {mag} {tiny}))"
    invalid = f"(or (bvugt {x} #x7f800000) (bvugt {y} #x7f800000) " \
              f"(and (= {x} {word(0)}) (= {y} {word(0)})) (and (= {x} #x7f800000) (= {y} #x7f800000)))"
    val = f"(ite (or (= {x} #x7f800000) (= {y} {word(0)})) #x7f800000 " \
          f"(ite (or (= {x} {word(0)}) (= {y} #x7f800000)) {word(0)} {finite}))"
    result = m.read("%eax", 32)
    m.expect("%eax", f"(ite {invalid} #x7fc00000 (bvor {sign} {val}))")
    m.verify(z3, "normal/subnormal rounding, overflow, signed zeros, infinities and NaNs")

    # Encode a rounding-equivalent positive magnitude with two extra precision
    # bits and an 11-bit exponent. Classes 0,1,2,3 represent r/d equal to
    # zero, below one half, exactly one half, or above one half.
    m.lines[0] = "(set-logic QF_FPBV)"
    tail = "(ite (= r #x00000000) #b00 (ite (bvult (bvadd r r) d) #b01 " \
           "(ite (= (bvadd r r) d) #b10 #b11)))"
    bits = f"(concat ((_ extract 31 31) {sign}) ((_ extract 10 0) (bvadd e {word(896)})) " \
           f"((_ extract 22 0) q) {tail})"
    witness = f"((_ to_fp 11 26) {bits})"
    rounded = f"(fp.to_ieee_bv ((_ to_fp 8 24) RNE {witness}))"
    is_finite = f"(and (bvugt {x} {word(0)}) (bvult {x} #x7f800000) " \
                f"(bvugt {y} {word(0)}) (bvult {y} #x7f800000))"
    m.checks.append(f"(=> {is_finite} (= {result} {rounded}))")
    m.verify(z3, "native finite result equals IEEE RNE conversion of exact rounding class")

    # IEEE equality distinguishes signed zeros via the returned bits. NaNs
    # admit multiple encodings, so canonicalize before requesting their bits.
    div = "(fp.div RNE ((_ to_fp 8 24) a) ((_ to_fp 8 24) b))"
    expected = f"(ite (fp.isNaN {div}) #x7fc00000 (fp.to_ieee_bv {div}))"
    m.lines.append(f"(assert (not {is_finite}))")
    m.checks.append(f"(= {result} {expected})")
    m.verify(z3, "all exceptional inputs agree with canonical IEEE fp.div")


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("library", type=Path)
    cli.add_argument("z3", type=Path)
    args = cli.parse_args()
    check(args.library, args.z3)
