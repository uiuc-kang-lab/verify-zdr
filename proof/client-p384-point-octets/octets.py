"""Execute the selected prime-field octet decoder with symbolic SEC 1 input bytes."""

from dataclasses import dataclass

from triton import AST_NODE, EXCEPTION, Instruction, SOLVER, SOLVER_STATE
from request_execution import Counterexample, Request

from dispatch import GROUP_METHOD, P

PUBLIC = 0x3C9CA4
DECODER = 0x3D0E50
COMPRESSED = 0x3C9AD0
AFFINE = 0x3C73F4
INFINITY = 0x3C72C0
RETURN = 0x71000000


# This is a partition of all tag bytes. The unreachable tag for a zero-length
# input is deliberately unconstrained. Each length is an arbitrary size_t.
@dataclass(frozen=True)
class Case:
    tag: int
    width: str
    x_in: bool = True
    y_in: bool = True
    parity_ok: bool = True

    @property
    def size(self):
        return {0: 1, 2: 49, 3: 49, 4: 97, 6: 97, 7: 97}.get(self.tag, 0)

    @property
    def outcome(self):
        if self.width != "exact" or not self.x_in:
            return "reject"
        if self.tag == 0:
            return "infinity"
        if self.tag in (2, 3):
            return "compressed"
        return "affine" if self.y_in and self.parity_ok else "reject"

    def name(self):
        return (
            f"tag_{self.tag:02x}_{self.width}_"
            f"x{int(self.x_in)}_y{int(self.y_in)}_parity{int(self.parity_ok)}"
        )


def partitions():
    yield Case(0, "empty")
    for tag in (1, 5, 8):  # The last case represents every tag in [8,255].
        yield Case(tag, "invalid")
    for tag in (0, 2, 3, 4, 6, 7):
        yield Case(tag, "wrong")
        yield Case(tag, "exact")
        if tag:
            yield Case(tag, "exact", x_in=False)
        if tag in (4, 6, 7):
            yield Case(tag, "exact", y_in=False)
        if tag in (6, 7):
            yield Case(tag, "exact", parity_ok=False)


def guard(case, a, n, tag, x, y):
    if case.width == "empty":
        return n == 0
    terms = [n != 0, a.bvuge(tag, a.bv(8, 8)) if case.tag == 8 else tag == case.tag]
    if case.width in ("wrong", "exact"):
        terms.append(n != case.size if case.width == "wrong" else n == case.size)
    if case.width == "exact" and case.tag:
        xin = a.bvult(x, a.bv(P, 384))
        terms.append(xin if case.x_in else a.lnot(xin))
        if case.x_in and case.tag in (4, 6, 7):
            yin = a.bvult(y, a.bv(P, 384))
            terms.append(yin if case.y_in else a.lnot(yin))
            if case.y_in and case.tag in (6, 7):
                same = a.extract(0, 0, y) == a.extract(0, 0, tag)
                terms.append(same if case.parity_ok else a.lnot(same))
    return a.land(terms)


def exhaustive(data):
    """Discharge coverage, pairwise exclusivity and the public route description."""
    m = Request(data)
    a = m.a
    n, tag, x, y = (m.symbol(k, 0, w) for k, w in (("length", 64), ("tag", 8), ("x", 384), ("y", 384)))
    cases = list(partitions())
    guards = [guard(c, a, n, tag, x, y) for c in cases]
    count = m.bv(0, 6)
    for g in guards:
        count = count + a.ite(g, m.bv(1, 6), m.bv(0, 6))
    inf = a.land([n == 1, tag == 0])
    compressed = a.land([n == 49, a.lor([tag == 2, tag == 3]), a.bvult(x, m.bv(P, 384))])
    hybrid = a.land([a.lor([tag == 6, tag == 7]), a.extract(0, 0, tag) == a.extract(0, 0, y)])
    affine = a.land(
        [n == 97, a.lor([tag == 4, hybrid]), a.bvult(x, m.bv(P, 384)), a.bvult(y, m.bv(P, 384))]
    )
    route = {
        "infinity": inf,
        "compressed": compressed,
        "affine": affine,
        "reject": a.lnot(a.lor([inf, compressed, affine])),
    }
    goals = [
        count == 1,
        *[a.lor([a.lnot(g), route[c.outcome]]) for c, g in zip(cases, guards, strict=True)],
    ]
    result = {}
    for name, solver in (("Z3", SOLVER.Z3), ("Bitwuzla", SOLVER.BITWUZLA)):
        m.t.setSolver(solver)
        _, status, _ = m.t.getModel(a.lnot(a.land(goals)), status=True, timeout=15000)
        if status != SOLVER_STATE.UNSAT:
            raise ValueError(name + " did not verify the SEC 1 partition")
        result[name] = "unsat"
    return result


class Octets(Request):
    def __init__(self, data, symbols, method, case):
        super().__init__(data)
        self.helpers = {pc: name for name, (pc, _) in symbols.items()}
        self.case = case
        self.events = []
        self.havoc("entry")
        self.stack = self.region("stack", 0x20000000, 256)
        self.entry_sp = self.stack.pointer + self.bv(256)
        self.domain.append((self.entry_sp & self.bv(15)) == self.bv(0))
        self.reg(self.r.sp, self.entry_sp)
        self.saved = {}
        for i in range(19, 30):
            self.saved[i] = self.symbol(f"old_x{i}", 0x78000000 + i * 16)
            self.reg(getattr(self.r, f"x{i}"), self.saved[i])
        self.caller_lr = self.symbol("caller_lr", RETURN)
        self.reg(self.r.x30, self.caller_lr)
        self.objects = {
            name: self.region(name, 0x21000000 + i * 0x1000, size, writable)
            for i, (name, size, writable) in enumerate(
                (
                    ("group", 176, False),
                    ("point", 64, True),
                    ("wire", 97, False),
                    ("ctx", 64, True),
                    ("field", 24, False),
                    ("scratch_x", 24, True),
                    ("scratch_y", 24, True),
                )
            )
        }
        group, point, wire = [self.objects[k] for k in ("group", "point", "wire")]
        self.obj = {k: r.pointer for k, r in self.objects.items()}
        self.mem(group.witness, self.bv(GROUP_METHOD))
        self.mem(point.witness, self.bv(GROUP_METHOD))
        self.mem(group.witness + 32, self.bv(715, 32))
        self.mem(point.witness + 8, self.bv(715, 32))
        self.mem(group.witness + 64, self.obj["field"])
        self.t.setConcreteMemoryAreaValue(GROUP_METHOD, method)
        self.immutable.update(range(GROUP_METHOD, GROUP_METHOD + len(method)))
        n = {"empty": 0, "invalid": 12, "wrong": 17, "exact": case.size}[case.width]
        self.length = self.symbol("slice_length", n)
        self.tag = self.symbol("tag", case.tag, 8)
        self.mem(wire.witness, self.tag)
        # Materializing all bytes of a coordinate permits a statement about BE
        # of the original slice. Only valid length paths read those coordinates.
        x = 1 if case.x_in else P
        parity = case.tag & 1 if case.parity_ok else 1 - (case.tag & 1)
        y = 2 + parity if case.y_in else P
        self.integer = {}
        self.imported = {}
        for name, start, value in (("x", 1, x), ("y", 49, y)):
            octets = []
            for i, b in enumerate(value.to_bytes(48, "big")):
                octet = self.symbol(f"{name}{i}", b, 8)
                self.mem(wire.witness + start + i, octet)
                octets.append(octet)
            self.integer[name] = self.a.concat(octets)
        self.domain.append(
            guard(case, self.a, self.length, self.tag, self.integer["x"], self.integer["y"])
        )
        for i, v in enumerate(
            (self.obj["group"], self.obj["point"], wire.pointer, self.length, self.obj["ctx"])
        ):
            self.reg(getattr(self.r, f"x{i}"), v)
        self.reg(self.r.pc, self.bv(PUBLIC))

    def args(self, label, *values):
        for i, value in enumerate(values):
            self.add(label + f".x{i}", self.word(f"x{i}"), value)

    def summary(self, pc):
        name = self.helpers.get(pc)
        if name not in (
            "BN_num_bits",
            "BN_CTX_start",
            "BN_CTX_get",
            "BN_bin2bn",
            "BN_ucmp",
            "BN_is_odd",
            "ERR_new",
            "ERR_set_debug",
            "ERR_set_error",
            "BN_CTX_end",
            "BN_CTX_free",
        ):
            return False
        lr = self.word("x30")
        site = lr.evaluate() - 4
        self.add("helper link", lr, site + 4)
        o = self.obj
        result = None
        if name == "BN_num_bits":
            self.args("field width", o["field"])
            result = self.bv(384)
        elif name in ("BN_CTX_start", "BN_CTX_end"):
            self.args(name, o["ctx"])
        elif name == "BN_CTX_free":
            # The actual Rust caller supplies a context. The native cleanup
            # calls free(NULL) for the internally allocated-context variable.
            self.args(name, 0)
        elif name == "BN_CTX_get":
            self.args("pool", o["ctx"])
            result = o[{0x3D1008: "scratch_x", 0x3D1018: "scratch_y"}[site]]
        elif name == "BN_bin2bn":
            label, offset = {0x3D1034: ("x", 1), 0x3D10CC: ("y", 49)}[site]
            self.args("import " + label, o["wire"] + self.bv(offset), 48, o["scratch_" + label])
            self.add(
                "import within input",
                self.a.bvuge(self.length, self.bv(offset + 48)),
                self.bv(0) == self.bv(0),
            )
            # Read the actual argument's 48 bytes (including the last byte)
            # from the original slice under the authenticated import contract.
            ptr = self.word("x0")
            raw = [self.at_pointer("import byte", ptr + self.bv(i), 1) for i in range(48)]
            self.imported[label] = self.a.concat(raw)
            self.add("big-endian " + label, self.imported[label], self.integer[label])
            result = o["scratch_" + label]
        elif name == "BN_ucmp":
            label = {0x3D1044: "x", 0x3D10DC: "y"}[site]
            self.args("field comparison " + label, o["scratch_" + label], o["field"])
            # Only the sign is promised, allowing every 32-bit return with
            # the correct sign. The public comparator proof supplies that sign.
            lt = self.a.bvult(self.imported[label], self.bv(P, 384))
            status = self.symbol("comparison_" + label, 0xFFFFFFFF if lt.evaluate() else 0, 32)
            bit = self.a.extract(31, 31, status)
            self.domain.append(bit == self.a.ite(lt, self.bv(1, 1), self.bv(0, 1)))
            result = self.a.zx(32, status)
        elif name == "BN_is_odd":
            self.args("hybrid y parity", o["scratch_y"])
            result = self.a.zx(63, self.a.extract(0, 0, self.imported["y"]))
        self.events.append((name, site))
        self.havoc(f"after_{site:x}")
        if result is not None:
            self.reg(self.r.x0, result)
        self.reg(self.r.pc, lr)
        return True

    def execute(self):
        for _ in range(200):
            pc = self.word("pc").evaluate()
            self.add("selected control flow", self.word("pc"), self.caller_lr if pc == RETURN else pc)
            if pc in (COMPRESSED, AFFINE, INFINITY, RETURN):
                break
            self.steps.append(pc)
            if self.summary(pc):
                continue
            if not (PUBLIC <= pc < 0x3C9D74 or DECODER <= pc < 0x3D1154):
                raise ValueError(f"unexpected decoder target {pc:#x}")
            ins = Instruction(pc, self.static(pc, 4, 5))
            if self.t.processing(ins) != EXCEPTION.NO_FAULT:
                raise ValueError(f"unsupported instruction {pc:#x}")
            for cell, _ in ins.getLoadAccess():
                self.access(cell, False)
                if self.locate(cell.getAddress(), cell.getSize()) is self.objects["wire"]:
                    self.add(
                        "tag within supplied length",
                        self.a.bvuge(self.length, self.bv(1)),
                        self.bv(0) == self.bv(0),
                    )
            for cell, _ in ins.getStoreAccess():
                self.access(cell, True)
                if self.locate(cell.getAddress(), cell.getSize()) is not self.stack:
                    raise ValueError("decoder wrote outside its stack before a coordinate setter")
        else:
            raise ValueError("decoder cut failed to terminate")
        expected = {"compressed": COMPRESSED, "affine": AFFINE, "infinity": INFINITY, "reject": RETURN}[
            self.case.outcome
        ]
        if pc != expected:
            raise Counterexample(f"unexpected {self.case.name()} outcome {pc:#x}")
        if DECODER not in self.steps:
            raise ValueError("public method did not dispatch to the prime-field decoder")
        o = self.obj
        if pc in (AFFINE, COMPRESSED):
            if "x" not in self.imported:
                raise ValueError("coordinate setter received no imported X")
            if pc == COMPRESSED:
                self.args(
                    "compressed setter",
                    o["group"],
                    o["point"],
                    o["scratch_x"],
                    self.a.zx(63, self.a.extract(0, 0, self.tag)),
                    o["ctx"],
                )
            else:
                if "y" not in self.imported:
                    raise ValueError("affine setter received no imported Y")
                self.args(
                    "affine setter", o["group"], o["point"], o["scratch_x"], o["scratch_y"], o["ctx"]
                )
            self.add(
                "setter return address", self.word("x30"), 0x3D10B4 if pc == COMPRESSED else 0x3D1130
            )
        else:
            self.add("restored SP", self.word("sp"), self.entry_sp)
            for i, val in self.saved.items():
                self.add(f"restored x{i}", self.word(f"x{i}"), val)
            if pc == INFINITY:
                self.args("infinity setter", o["group"], o["point"])
                self.add("tail return", self.word("x30"), self.caller_lr)
            else:
                self.add("decoder rejection", self.word("w0"), 0)
        results = self.prove()
        return {
            "outcome": self.case.outcome,
            "end": hex(pc),
            "instructions": len(self.steps),
            "helper_calls": [[str(n), hex(p)] for n, p in self.events],
            "solver_batches": results,
        }

    def prove(self):
        pre = self.a.land(self.domain)
        if not pre.evaluate():
            raise ValueError("inconsistent case witness")
        variables = self.a.search(pre, AST_NODE.VARIABLE)
        witness = self.a.land(
            [pre, *[v == self.bv(v.evaluate(), v.getBitvectorSize()) for v in variables]]
        )
        results = {}
        for solver, kind in (("Z3", SOLVER.Z3), ("Bitwuzla", SOLVER.BITWUZLA)):
            self.t.setSolver(kind)
            _, status, _ = self.t.getModel(witness, status=True, timeout=15000)
            if status != SOLVER_STATE.SAT:
                raise ValueError(f"{solver}: case witness unproved")
            results[solver] = self.verify_groups(pre)
        return results


def parity_cases(data, images, method):
    """Prove BN_is_odd on the zero and positive normalized import representations."""
    outcomes = {}
    for positive in (False, True):
        m = Octets(data, images, method, Case(0, "empty"))
        descriptor = m.objects["scratch_y"]
        limbs = m.region("y_limbs", 0x23000000, 48, False)
        integer = m.symbol("arbitrary_imported_y", 3 if positive else 0, 384)
        top = m.symbol("normalized_limb_count", 6 if positive else 0, 32)
        m.domain.extend(
            (
                [integer != 0, m.a.bvuge(top, m.bv(1, 32)), m.a.bvule(top, m.bv(6, 32))]
                if positive
                else [integer == 0, top == 0]
            )
        )
        m.mem(descriptor.witness, limbs.pointer)
        m.mem(descriptor.witness + 8, top)
        m.mem(limbs.witness, m.a.extract(63, 0, integer))
        m.reg(m.r.x0, descriptor.pointer)
        m.reg(m.r.pc, m.bv(images["BN_is_odd"][0]))
        start, code = images["BN_is_odd"]
        while (pc := m.word("pc").evaluate()) != RETURN:
            if not start <= pc < start + len(code) or len(m.steps) > 12:
                raise ValueError("unexpected native parity control flow")
            m.steps.append(pc)
            m.add("parity control flow", m.word("pc"), pc)
            ins = Instruction(pc, m.static(pc, 4, 5))
            if m.t.processing(ins) != EXCEPTION.NO_FAULT or ins.getStoreAccess():
                raise ValueError("unexpected parity instruction or write")
            for cell, _ in ins.getLoadAccess():
                m.access(cell, False)
        m.add("parity return PC", m.word("pc"), m.caller_lr)
        m.add(
            "parity of the big-endian coordinate", m.word("w0"), m.a.zx(31, m.a.extract(0, 0, integer))
        )
        outcomes["positive" if positive else "zero"] = {
            "instructions": len(m.steps),
            "solver_batches": m.prove(),
        }
    return outcomes
