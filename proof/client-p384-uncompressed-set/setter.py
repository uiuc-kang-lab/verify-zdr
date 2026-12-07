"""Execute the selected setter from the last uncompressed-octet call site."""

from dataclasses import dataclass
from dispatch import GROUP_METHOD, P
from layout import SP, callee, initialize, require
from machine import constant
from trace import Run

SET = "EC_POINT_set_affine_coordinates"
ON = "EC_POINT_is_on_curve"
OCT = "ossl_ec_GFp_simple_oct2point"
FIELD = "ossl_ec_GFp_mont_field_"
SLOTS = {
    120: "ossl_ec_GFp_simple_point_set_affine_coordinates",
    184: "ossl_ec_GFp_simple_is_at_infinity",
    192: "ossl_ec_GFp_simple_is_on_curve",
    248: FIELD + "mul",
    256: FIELD + "sqr",
    280: FIELD + "encode",
    296: FIELD + "set_to_one",
}
NAMES = (
    SET,
    ON,
    OCT,
    *SLOTS.values(),
    "EC_POINT_set_Jprojective_coordinates_GFp",
    "ossl_ec_GFp_simple_set_Jprojective_coordinates_GFp",
    "EC_POINT_is_at_infinity",
    "BN_is_zero",
    "BN_is_one",
    "BN_value_one",
    "BN_nnmod",
    "BN_ucmp",
    "BN_copy",
    "BN_to_montgomery",
    "BN_mod_mul_montgomery",
    "BN_mod_add_quick",
    "BN_CTX_get",
    "BN_CTX_start",
    "BN_CTX_end",
    "BN_CTX_free",
    "ERR_new",
    "ERR_set_debug",
    "ERR_set_error",
)
(
    G,
    PT,
    CTX,
    MOD,
    MONT,
    COEF_A,
    COEF_B,
    GROUP_ONE,
    INPUT_X,
    INPUT_Y,
    X,
    Y,
    Z,
    T1,
    T2,
    T3,
    T4,
) = (0x220000 + i * 0x1000 for i in range(17))
COORDS = (X, Y, Z)
TMP = (T1, T2, T3, T4)
R = 1 << 384


@dataclass(frozen=True)
class Element:
    name: str
    montgomery: bool


def run(code, pcs, constants, comparison):
    m = Run(code)
    initialize(m)
    # These are the five registers on the positive path after both field
    # range checks in oct2point. Execute the original argument moves and BL.
    for reg, val in {23: G, 22: PT, 25: INPUT_X, 26: INPUT_Y, 20: CTX}.items():
        m.set(f"x{reg}", val)
    saved = {n: m.read(f"x{n}") for n in range(19, 30)}
    one, one_data = constants["one"], constants["one_data"]
    env = {
        INPUT_X: Element("x", False),
        INPUT_Y: Element("y", False),
        one: Element("one", False),
        COEF_A: Element("a", True),
        COEF_B: Element("b", True),
        GROUP_ONE: Element("one", True),
    }
    for obj, offset, value in (
        (G, 0, GROUP_METHOD),
        (G, 64, MOD),
        (G, 96, COEF_A),
        (G, 104, COEF_B),
        (G, 120, MONT),
        (G, 128, GROUP_ONE),
        (PT, 0, GROUP_METHOD),
        (PT, 16, X),
        (PT, 24, Y),
        (PT, 32, Z),
        (one, 0, one_data),
        (Z, 0, 0x380000),
    ):
        m.store(obj + offset, constant(value))
    for obj, offset, value in (
        (G, 32, 715),
        (PT, 8, 715),
        (PT, 40, 0),
        (GROUP_METHOD, 4, 406),
        (one, 8, 1),
        (one, 16, 0),
    ):
        m.store(obj + offset, constant(value, 32))
    m.store(one_data, constant(1))
    for offset, target in constants["slots"].items():
        m.store(GROUP_METHOD + offset, constant(target))
    m.writable = [(SP - 768, SP), (PT + 40, PT + 44)]
    steps, writes, gate = [], [], []
    scope = gets = 0

    def leaf(_, target):
        nonlocal scope, gets
        name = pcs.by_pc[target]
        if name == "BN_nnmod":
            dest, src, prime, context = m.args(4)
            require(
                (prime, context) == (MOD, CTX)
                and dest in COORDS
                and src in (INPUT_X, INPUT_Y, one),
                "field remainder modulus, source or destination",
            )
            require(not env[src].montgomery, "expected ordinary input")
            # Replayed division gives src unchanged, normalized, for src<p.
            env[dest] = env[src]
            if src == one:
                require(
                    dest == Z
                    and m.load(one_data, 64).value == 1
                    and m.load(one + 8, 32).value == 1
                    and m.load(one + 16, 32).value == 0,
                    "incorrect static BIGNUM one",
                )
                m.store(dest + 8, constant(1, 32))
                m.store(dest + 16, constant(0, 32))
                m.store(m.load(dest, 64).value, constant(1))
            writes.append(("reduce", dest, env[dest].name))
            value = 1
        elif name == "BN_to_montgomery":
            dest, src, domain, context = m.args(4)
            require(
                (domain, context) == (MONT, CTX)
                and dest == src
                and src in (X, Y)
                and not env[src].montgomery,
                "coordinate conversion source or field context",
            )
            env[dest] = Element(env[src].name, True)
            writes.append(("encode", dest, env[dest].name))
            value = 1
        elif name == "BN_copy":
            require(
                m.args(2) == [Z, GROUP_ONE] and env[Z] == Element("one", False),
                "group one copy",
            )
            env[Z] = env[GROUP_ONE]
            raw = R % P
            m.store(Z + 8, constant((raw.bit_length() + 63) // 64, 32))
            m.store(Z + 16, constant(0, 32))
            for i in range((raw.bit_length() + 63) // 64):
                m.store(m.load(Z, 64).value + 8 * i, constant(raw >> (64 * i)))
            writes.append(("copy", Z, "one"))
            value = Z
        elif name in ("BN_CTX_start", "BN_CTX_end", "BN_CTX_get", "BN_CTX_free"):
            if name == "BN_CTX_free":
                require(m.args(1) == [0], "free of caller context")
                value = None
            else:
                require(m.args(1) == [CTX], "scratch frame identity")
                if name == "BN_CTX_start":
                    require(scope == 0, "nested curve frame")
                    scope = 1
                    value = None
                elif name == "BN_CTX_end":
                    require(scope == 1, "unbalanced curve frame")
                    scope = 0
                    value = None
                else:
                    require(scope == 1 and gets < len(TMP), "unknown curve scratch")
                    value = TMP[gets]
                    gets += 1
        elif name in ("BN_mod_mul_montgomery", "BN_mod_add_quick"):
            if name == "BN_mod_mul_montgomery":
                dest, left, right, domain, context = m.args(5)
                require(
                    (domain, context) == (MONT, CTX), "product on a different field"
                )
                op = "mul"
            else:
                dest, left, right, prime = m.args(4)
                require(prime == MOD, "addition on a different field")
                op = "add"
            require(
                scope == 1
                and dest in TMP
                and env[left].montgomery
                and env[right].montgomery,
                "invalid field representation or destination",
            )
            steps.append((op, env[left].name, env[right].name))
            env[dest] = Element(f"v{len(steps) - 1}", True)
            value = 1
        elif name == "BN_ucmp":
            left, right = m.args(2)
            require(
                scope == 1 and env[left].montgomery and env[right].montgomery,
                "comparison representation",
            )
            gate.append((env[left].name, env[right].name))
            value = comparison
        elif name in ("ERR_new", "ERR_set_debug", "ERR_set_error"):
            value = None
        else:
            return False
        callee(m, None if value is None else constant(value))
        return True

    pc = 0x3D1118
    tail_leaves = {pcs["BN_mod_mul_montgomery"], pcs["BN_to_montgomery"]}
    for _ in range(600):
        if pc == 0x3D1130:
            break
        if pc == pcs[ON]:
            require(
                [env.get(c) for c in COORDS]
                == [Element("x", True), Element("y", True), Element("one", True)]
                and m.load(PT + 40, 32).value == 1,
                "curve check did not receive the initialized unit point",
            )
        if pc in tail_leaves:
            back = m.addr(m.read("x30"))
            require(leaf(m, pc), "unknown arithmetic leaf")
            pc = back
        else:
            pc = m.step(pc, leaf)
    else:
        raise ValueError("unexpected setter path")
    require(
        scope == 0
        and gets == 4
        and not m.guards
        and m.read("sp").value == SP
        and all(m.read(f"x{n}") == v for n, v in saved.items()),
        "incomplete curve check or ABI restore",
    )
    require(
        writes
        == [
            ("reduce", X, "x"),
            ("encode", X, "x"),
            ("reduce", Y, "y"),
            ("encode", Y, "y"),
            ("reduce", Z, "one"),
            ("copy", Z, "one"),
        ],
        "wrong assignment order",
    )
    coords = [env[c] for c in COORDS]
    require(
        coords == [Element("x", True), Element("y", True), Element("one", True)]
        and m.load(PT + 40, 32).value == 1,
        "incorrect stored coordinates or unit flag",
    )
    require(
        steps
        == [
            ("mul", "x", "x"),
            ("add", "v0", "a"),
            ("mul", "v1", "x"),
            ("add", "v2", "b"),
            ("mul", "y", "y"),
        ]
        and gate == [("v4", "v3")],
        "wrong compared curve expression",
    )
    status = m.read("w0").value
    require(
        status == int(comparison == 0)
        and m.step(pc, leaf) == (0x3D10B8 if status else 0x3D1134),
        "wrong caller result for curve comparison",
    )
    return dict(
        status=status,
        steps=steps,
        compare=gate[0],
        coordinates=[c.name for c in coords],
        field_operations=len(steps),
        unit_flag=1,
    )
