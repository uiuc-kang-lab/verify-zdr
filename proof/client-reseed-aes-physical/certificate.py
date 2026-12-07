"""Independently certify every XOR normalisation shape used by the measured programs."""
import hashlib
import subprocess
from collections import Counter
from fips import Bytes


def xor(values):
    if len(values) == 1:
        return values[0]
    return "(bvxor " + " ".join(values) + ")"


def scalar(value):
    return f"#x{value:02x}"


class Audit(Bytes):
    def __init__(self):
        super().__init__()
        self.inverse = {}
        self.forms = set()
        self.variables = set()
        self.operations = Counter()

    def atom(self, label):
        c, atoms = super().atom(label)
        [i] = atoms
        if self.inverse.setdefault(i, label) != label:
            raise ValueError("merged different nonlinear byte applications")
        return c, atoms

    def equation(self, inputs, output, use_double):
        supports = [t[1] for t in inputs]
        result_atoms = output[1]
        if use_double:
            tags = [self.inverse[k] for k in result_atoms]
            if any(tag[0] != "double" for tag in tags):
                raise ValueError("nonlinear output in byte doubling")
            result_atoms = frozenset(tag[1] for tag in tags)
        supports.append(result_atoms)
        # Group independent byte variables only by which operands use them.
        # Each group denotes an arbitrary byte XOR, including all singleton cases.
        grouped = set()
        for k in set().union(*supports):
            grouped.add(sum(1 << j for j, support in enumerate(supports) if k in support))
        def expression(j, c):
            values = [scalar(c)] if c else []
            for mask in sorted(grouped):
                if mask & (1 << j):
                    sym = f"a{mask}"
                    self.variables.add(sym)
                    values.append("(xt " + sym + ")" if use_double and j == len(inputs) else sym)
            return xor(values or ["#x00"])
        terms = [expression(i, t[0]) for i, t in enumerate(inputs)]
        left = "(xt " + terms[0] + ")" if use_double else xor(terms)
        self.forms.add("(distinct " + left + " " + expression(len(inputs), output[0]) + ")")
        return output

    def add(self, *terms):
        self.operations["byte XOR"] += 1
        return self.equation(terms, super().add(*terms), False)

    def times2(self, term):
        self.operations["multiply by 02"] += 1
        return self.equation([term], super().times2(term), True)

    def sub(self, term):
        self.operations["byte substitution"] += 1
        result = super().sub(term)
        if any(self.inverse[j] != ("substitute", term) for j in result[1]):
            raise ValueError("inconsistent byte substitution")
        return result


def verify(audits, z3, work):
    forms = sorted(set().union(*(a.forms for a in audits)))
    symbols = sorted(set().union(*(a.variables for a in audits)))
    program = ["(set-logic QF_BV)", "(define-fun xt ((x (_ BitVec 8))) (_ BitVec 8) "
               "(bvxor (bvshl x #x01) (ite (bvult x #x80) #x00 #x1b)))"]
    program.extend(f"(declare-fun {s} () (_ BitVec 8))" for s in symbols)
    program.extend(["(assert (or", *forms, "))", "(check-sat)"])
    data = ("\n".join(program)+"\n").encode()
    path = work / "byte-arithmetic.smt2"
    path.write_bytes(data)
    run = subprocess.run([z3, "-smt2", path], capture_output=True, timeout=60)
    if (run.returncode, run.stdout.strip(), run.stderr) != (0, b"unsat", b""):
        raise ValueError("reachable byte equality certificate failed: " + repr(run.stdout[:350]))
    return dict(certificate_sha256=hashlib.sha256(data).hexdigest(), universal_shapes=len(forms),
                applications=dict(sum((a.operations for a in audits),Counter())))
