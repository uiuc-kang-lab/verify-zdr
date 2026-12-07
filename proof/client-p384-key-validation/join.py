"""Replace just the quick-check cut in the copied-key proof with its native instructions."""

from unittest.mock import patch
from dispatch import B, GX, GY, P
from key_machine import Proof
from width import Counterexample, Machine
from triton import SOLVER_STATE
import route as copied

R = 1 << 384
QUICK = "ossl_ec_key_public_check_quick"
GET = "EC_POINT_get_affine_coordinates"
CURVE = "EC_POINT_is_on_curve"
EXTRA = (
    GET,
    CURVE,
    "EC_GROUP_get_field_type",
    "BN_is_negative",
    "BN_cmp",
    "EC_POINT_is_at_infinity",
    "ossl_ec_GFp_simple_is_at_infinity",
    "BN_is_zero",
    "ossl_ec_GFp_simple_point_get_affine_coordinates",
    "ossl_ec_GFp_simple_is_on_curve",
    "ossl_ec_GFp_mont_field_decode",
    "BN_from_montgomery",
    "ossl_ec_GFp_mont_field_mul",
    "ossl_ec_GFp_mont_field_sqr",
    "BN_mod_mul_montgomery",
    "BN_mod_add_quick",
    "BN_ucmp",
    "BN_CTX_start",
    "BN_CTX_get",
    "BN_CTX_end",
)
TABLE = {
    128: "ossl_ec_GFp_simple_point_get_affine_coordinates",
    184: "ossl_ec_GFp_simple_is_at_infinity",
    192: "ossl_ec_GFp_simple_is_on_curve",
    248: "ossl_ec_GFp_mont_field_mul",
    256: "ossl_ec_GFp_mont_field_sqr",
    288: "ossl_ec_GFp_mont_field_decode",
    336: "ossl_ec_key_simple_check_key",
}


def check(ok, message):
    if not ok:
        raise Counterexample(message)


def joined(code, symbols, tables, setter_trace):
    observations = {}

    class Checked(Proof):
        def run(self, entry, stop, hooks):
            addr = lambda name: self.regions[name].base
            additions = [
                "prime",
                "mont",
                "a",
                "b",
                "outer_x",
                "outer_y",
                *[f"t{i}" for i in range(4)],
                "one_limbs",
            ]
            constants = {
                "prime": P,
                "a": ((P - 3) * R) % P,
                "b": (B * R) % P,
                "rr": R * R % P,
                "embedded_prime": P,
            }
            additions.extend(
                [k + "_limbs" for k in constants] + ["outer_x_limbs", "outer_y_limbs"]
            )
            for i, name in enumerate(additions):
                length = 24
                if name.endswith("_limbs"):
                    length = 48
                elif name == "mont":
                    length = 96
                immutable = (
                    name in ("prime", "mont", "a", "b")
                    or name.removesuffix("_limbs") in constants
                )
                self.region(name, 0x7000000 + 4096 * i, length, not immutable)
            for offset, name in ((64, "prime"), (96, "a"), (104, "b"), (120, "mont")):
                self.store("cloned_group", offset, 8, addr(name))
            for k, v in constants.items():
                obj = "mont" if k in ("rr", "embedded_prime") else k
                off = 24 if k == "embedded_prime" else 0
                self.store(obj, off, 8, addr(k + "_limbs"))
                self.store(obj, off + 8, 4, 6)
                self.store(obj, off + 12, 4, 6)
                self.store(obj, off + 16, 4, 0)
                for i in range(6):
                    self.store(k + "_limbs", i * 8, 8, (v >> (64 * i)) % (1 << 64))
            self.store("mont", 72, 8, -pow(P, -1, 1 << 64) % (1 << 64))
            self.store("mont", 80, 8, 0)
            self.store("mont", 88, 4, 384)
            # Set one real example solely to choose a path; the symbolic domain
            # below covers arbitrary canonical X and Y of every physical width.
            samples = {}
            coords = {"x": GX * R % P, "y": GY * R % P, "z": R % P}
            for k, val in coords.items():
                samples[k + "_top"] = (val.bit_length() + 63) // 64
                for i in range(6):
                    samples[f"{k}_w{i}"] = (val >> (64 * i)) % (1 << 64)
            for var in self.t.getSymbolicVariables().values():
                if var.getAlias() in samples:
                    self.t.setConcreteVariableValue(var, samples[var.getAlias()])

            def number(k, source):
                bn = k + ("src" if source else "dst")
                array = k + ("in" if source else "out")
                top = self.load(bn, 8, 4)
                ds = [
                    self.a.ite(
                        self.a.bvult(self.a.bv(i, 32), top),
                        self.load(array, 8 * i, 8),
                        self.a.bv(0, 64),
                    )
                    for i in reversed(range(6))
                ]
                return self.a.concat(ds)

            # These are the input pair's ordinary field elements. The numerical
            # subarticle discharges decode(encode(x))=x for each one. Therefore
            # the decoder cut may write this named value to its exact output.
            ordinary = {}
            for k, seed in (("x", GX), ("y", GY)):
                var = self.t.newSymbolicVariable(384, "ordinary_" + k)
                ordinary[k] = self.a.variable(var)
                self.t.setConcreteVariableValue(var, seed)
                self.domain.append(self.a.bvult(ordinary[k], self.a.bv(P, 384)))

            def natural_top(n):
                top = self.a.bv(0, 32)
                for i in range(6):
                    word = self.a.extract(64 * i + 63, 64 * i, n)
                    top = self.a.ite(word == 0, top, self.a.bv(i + 1, 32))
                return top

            self.domain.append(self.load("point", 40, 4) == 1)
            for k in coords:
                top = self.load(k + "src", 8, 4)
                n = number(k, True)
                natural = natural_top(n)
                self.domain.extend([natural == top, self.a.bvult(n, self.a.bv(P, 384))])
                if k == "z":
                    self.domain.append(n == self.a.bv(R % P, 384))

            def argv(*values):
                for i, v in enumerate(values):
                    fact = self.reg(f"x{i}") == v
                    check(fact.evaluate(), "wrong native operand at validation cut")
                    self.check(fact)

            def lr():
                return self.reg("x30").evaluate()

            def back(site, value):
                self.ret(site, value)

            decodes = []
            ranges = []
            steps = []
            gate = []
            scopes = []
            frame_events = []
            oncurve = []
            # Retain access traces across the real check, including its wrappers.
            self.os_entry = symbols["EC_KEY_check_key"][0]
            self.os_return = 0x38F2D0
            self.in_validation = False
            self.checked_stores = 0
            # The width-specific copy postcondition supplies the actual live words.
            # Prove they equal the particular caller operands before opening the
            # representation cut in the new quick-check proof.
            del hooks[symbols[QUICK][0]]

            def enter():
                argv(addr("key"), addr("check_ctx"))
                self.check(
                    self.load("key", 32, 8) == addr("duplicate"),
                    self.load("key", 24, 8) == addr("cloned_group"),
                    self.load("duplicate", 40, 4) == 1,
                )
                for k in coords:
                    self.check(number(k, False) == number(k, True))
                self.check(self.load("zdst", 8, 4) == 3)

            self.quick_entry = symbols[QUICK][0]
            self.enter_quick = enter

            # On this path the outer range frame allocates two outputs.
            # The getter opens a nested scratch frame. The later on-curve
            # computation can reuse the now released slots of the same BN_CTX.
            rows = {
                0x3C5338: ("range", ("outer_x", "outer_y")),
                0x3D35B4: ("getter", ("t0", "t1", "t2", "t3")),
                0x3D4214: ("curve", ("outer_x", "outer_y", "t0", "t1")),
            }

            def start():
                site = lr()
                label, slots = rows[site]
                argv(addr("check_ctx"))
                scopes.append([label, list(slots)])
                frame_events.append("start " + label)
                back(site, 0)

            def get():
                site = lr()
                argv(addr("check_ctx"))
                slot = scopes[-1][1].pop(0)
                frame_events.append("get " + slot)
                self.store(slot, 8, 4, 0)
                self.store(slot, 16, 4, 0)
                back(site, addr(slot))

            def end():
                site = lr()
                argv(addr("check_ctx"))
                name, remaining = scopes.pop()
                check(not remaining, "missing scratch")
                frame_events.append("end " + name)
                back(site, 0)

            outer_free = hooks[symbols["BN_CTX_free"][0]]

            def free_ctx():
                if lr() == 0x3C57A8:
                    return outer_free()
                site = lr()
                check(site in (0x3D37EC, 0x3D4418), "unexpected free")
                argv(0)
                back(site, 0)

            def decode():
                site = lr()
                i = len(decodes)
                sites = (0x3D360C, 0x3D3644, 0x3D3668)
                inp = ("zdst", "xdst", "ydst")[i]
                out = ("t0", "outer_x", "outer_y")[i]
                argv(addr(out), addr(inp), addr("mont"), addr("check_ctx"))
                check(
                    site == sites[i] and scopes[-1][0] == "getter",
                    "wrong affine decode",
                )
                self.check(number(inp[0], False) == number(inp[0], True))
                self.store(out, 16, 4, 0)
                if i == 0:
                    self.store(out, 0, 8, addr("one_limbs"))
                    self.store(out, 8, 4, 1)
                    self.store(out, 12, 4, 6)
                    self.store("one_limbs", 0, 8, 1)
                else:
                    n = ordinary[inp[0]]
                    top = natural_top(n)
                    self.store(out, 0, 8, addr(out + "_limbs"))
                    self.store(out, 8, 4, top)
                    self.store(out, 12, 4, 6)
                    for j in range(6):
                        # Only the active words are prescribed by the decoder.
                        word = self.a.extract(64 * j + 63, 64 * j, n)
                        stale = self.unknown(
                            out + "_limbs", j * 8, 8, 0x99, f"{out}_padding_{j}"
                        )
                        self.store(
                            out + "_limbs",
                            j * 8,
                            8,
                            self.a.ite(
                                self.a.bvult(self.a.bv(j, 32), top), word, stale
                            ),
                        )
                decodes.append((inp, out))
                back(site, 1)

            def compare_prime():
                site = lr()
                i = len(ranges)
                out = ("outer_x", "outer_y")[i]
                check(
                    site == (0x3C5398, 0x3C53B8)[i]
                    and decodes[i + 1][1] == out
                    and scopes[-1][0] == "range",
                    "range comparison origin",
                )
                argv(addr(out), addr("prime"))
                top = self.load(out, 8, 4)
                x = ordinary[("x", "y")[i]]
                value = self.a.concat(
                    [
                        self.a.ite(
                            self.a.bvult(self.a.bv(j, 32), top),
                            self.load(out + "_limbs", 8 * j, 8),
                            self.a.bv(0, 64),
                        )
                        for j in reversed(range(6))
                    ]
                )
                self.check(
                    value == x,
                    top == natural_top(x),
                    self.load(out, 16, 4) == 0,
                    self.a.bvult(value, self.a.bv(P, 384)),
                    self.load("prime", 8, 4) == 6,
                )
                ranges.append(out)
                # The numerical BN_cmp lemma applied to its decoded canonical
                # unsigned source gives the exact signed result -1.
                upper = self.t.newSymbolicVariable(32, f"compare_unused_upper_{i}")
                result = self.a.concat(
                    [self.a.variable(upper), self.a.bv(0xFFFF_FFFF, 32)]
                )
                back(site, result)

            locations = {"xdst": "x", "ydst": "y", "a": "a", "b": "b"}

            def name_at(i):
                p = self.reg(f"x{i}")
                names = [
                    k for k, v in self.regions.items() if v.address == p.evaluate()
                ]
                check(len(names) == 1, "field pointer outside known descriptors")
                self.check(p == addr(names[0]))
                return names[0]

            def field(add):
                site = lr()
                check(scopes[-1][0] == "curve", "curve scratch lifetime")
                out, left, right = (name_at(i) for i in range(3))
                if add:
                    argv(addr(out), addr(left), addr(right), addr("prime"))
                else:
                    argv(
                        addr(out),
                        addr(left),
                        addr(right),
                        addr("mont"),
                        addr("check_ctx"),
                    )
                check(
                    out in ("outer_x", "outer_y", "t0", "t1")
                    and left in locations
                    and right in locations,
                    "field operand or destination origin",
                )
                steps.append(
                    ["add" if add else "mul", locations[left], locations[right]]
                )
                locations[out] = f"v{len(steps) - 1}"
                back(site, 1)

            def equality():
                site = lr()
                p, q = name_at(0), name_at(1)
                gate.extend([locations[p], locations[q]])
                check(
                    site == 0x3D42D8
                    and steps == setter_trace["steps"]
                    and gate == setter_trace["compare"],
                    "compared field expression differs from the checked curve predicate",
                )
                # On the stated finite on-curve input, its defining equation
                # plus injectivity of the Montgomery encoding gives equality.
                oncurve.append(True)
                back(site, 0)

            funcs = {
                "BN_CTX_start": start,
                "BN_CTX_get": get,
                "BN_CTX_end": end,
                "BN_CTX_free": free_ctx,
                "BN_from_montgomery": decode,
                "BN_cmp": compare_prime,
                "BN_mod_mul_montgomery": lambda: field(False),
                "BN_mod_add_quick": lambda: field(True),
                "BN_ucmp": equality,
            }
            for name, fn in funcs.items():
                hooks[symbols[name][0]] = fn
            super().run(entry, stop, hooks)
            check(
                not scopes
                and ranges == ["outer_x", "outer_y"]
                and len(decodes) == 3
                and oncurve == [True],
                "missing validation predicate or frame cleanup",
            )
            unexpected = [
                n
                for n in (
                    "EC_POINT_mul",
                    "ossl_ec_key_private_check",
                    "ossl_ec_key_pairwise_check",
                )
                if symbols[n][0] in self.visited
            ]
            check(not unexpected, "unexpected subgroup/private-key path")
            inf = symbols["EC_POINT_is_at_infinity"][0]
            check(
                self.visited.count(inf) == 4
                and self.visited.count(symbols["EC_GROUP_get_field_type"][0]) == 1
                and self.visited.count(symbols["BN_is_negative"][0]) == 2
                and self.visited.count(symbols["EC_GROUP_get0_cofactor"][0]) == 1
                and self.visited.count(self.os_return) == 1,
                "missing validation stage",
            )
            observations.update(
                finite_checks=4,
                ordinary_sign_tests=2,
                absent_calls=[
                    "EC_POINT_mul",
                    "ossl_ec_key_private_check",
                    "ossl_ec_key_pairwise_check",
                ],
                decodes=decodes,
                range_outputs=ranges,
                field_program=steps,
                compared=gate,
                frames=frame_events,
                framed_native_stores=self.checked_stores,
                validation_entry=hex(self.os_entry),
                quick_entry=hex(self.quick_entry),
            )

        def finish(self):
            # A witness for the domain is cheap to check when the allocator's
            # actual disjoint sample bases are supplied. Only this SAT query is
            # specialized. The postcondition proof keeps every symbolic base.
            def discharge(m, *facts):
                pre = m.a.land(m.domain)
                failed = [i for i, term in enumerate(m.domain) if not term.evaluate()]
                if failed:
                    raise ValueError(
                        f"bad initial representative preconditions {failed}"
                    )
                example = [r.base == r.address for r in m.regions.values()]
                yes = m.t.getModel(
                    m.a.land([pre, *example]), status=True, timeout=60000
                )[1]
                if yes != SOLVER_STATE.SAT:
                    raise ValueError(f"cannot witness valid layout: {yes}")
                goal = m.a.land(list(facts))
                failure = m.a.land([pre, m.a.lnot(goal)])
                status = m.t.getModel(failure, status=True, timeout=120000)[1]
                if status == SOLVER_STATE.SAT:
                    raise Counterexample("validation postcondition differs")
                if status != SOLVER_STATE.UNSAT:
                    raise ValueError(f"solver could not decide {status}")

            with patch.object(Machine, "check", discharge):
                return super().finish()

        def step(self, pc):
            if pc == self.os_entry:
                self.in_validation = True
            if pc == self.quick_entry:
                self.enter_quick()
            if pc == 0x3C57A8:
                self.check(self.reg("w20") == 1)
            if pc == self.os_return:
                self.in_validation = False
            start = len(self.writes)
            super().step(pc)
            if self.in_validation:
                for address, size in self.writes[start:]:
                    region = self.regions["stack"]
                    offset = address.evaluate() - region.address
                    check(
                        0 <= offset and offset + size <= region.length,
                        "native validation wrote key/point storage",
                    )
                    self.check(address == region.base + offset)
                    self.checked_stores += 1

    with patch.object(copied, "Proof", Checked):
        route = copied.route(code, symbols, tables)
    return route | observations
