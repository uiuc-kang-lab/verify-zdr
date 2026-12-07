"""Extract the public four-bit Montgomery calculation from the locked Dalek source."""
from collections import Counter
import hashlib
import re
import tarfile
import tomllib
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PROJECTOR = ROOT / "proof/noise-packets/flight_history_vectors.rs"
MONT = "src/montgomery.rs"
CONSTANTS = "src/backend/serial/u64/constants.rs"
FIELD = "src/field.rs"


def package():
    packages = tomllib.loads((ROOT / "tee/Cargo.lock").read_text())["package"]
    dep, = (p for p in packages if p["name"] == "curve25519-dalek")
    name = f"{dep['name']}-{dep['version']}"
    registry = ROOT / ".tools/cargo/registry"
    for archive in sorted(registry.glob(f"cache/*/{name}.crate")):
        if hashlib.sha256(archive.read_bytes()).hexdigest() != dep["checksum"]:
            continue
        with tarfile.open(archive, "r:gz") as files:
            sources = {p: files.extractfile(f"{name}/{p}").read() for p in (MONT, CONSTANTS, FIELD)}
        unpacked = registry / "src" / archive.parent.name / name
        if any((unpacked / p).read_bytes() != blob for p, blob in sources.items()):
            raise ValueError("unpacked Dalek source differs from the locked crate")
        return name, dep["checksum"], {p: blob.decode() for p, blob in sources.items()}
    raise ValueError("could not find the locked Dalek crate")


def body(source, header):
    if source.count(header) != 1:
        raise ValueError("ambiguous or missing function " + header)
    start = source.index("{", source.index(header)) + 1
    depth = 1
    for pos in range(start, len(source)):
        depth += (source[pos] == "{") - (source[pos] == "}")
        if not depth:
            return source[start:pos]
    raise ValueError("unterminated function " + header)


def compact(source):
    return "".join(source.split())


def translate_step(source, constant):
    names = {"P.U": "x", "P.W": "z", "Q.U": "u", "Q.W": "w",
             "APLUS2_OVER_FOUR": f"(&{constant})", "affine_PmQ": "q"}
    coords = ("P.U", "P.W", "Q.U", "Q.W")
    output, lines, cost = {}, [], Counter()
    for statement in body(source, "fn differential_add_and_double(").split(";"):
        statement = statement.strip()
        if not statement:
            continue
        if item := re.fullmatch(r"let (t\d+)\s*=\s*(.+)", statement):
            name, expr = item.groups()
            if name in names or output:
                raise ValueError("unexpected temporary after write or redefinition")
            expr = expr.replace("&", "")
            if match := re.fullmatch(r"(\w+(?:\.\w+)?)\s*([-+*])\s*(\w+(?:\.\w+)?)", expr):
                left, operator, right = match.groups()
                cost[{"+": "add", "-": "sub", "*": "mul"}[operator]] += 1
                formula = f"(({names[left]} {operator} {names[right]}) rem &p_25519)"
            elif match := re.fullmatch(r"(\w+)\.square\(\)", expr):
                cost["square"] += 1
                formula = f"(({names[match[1]]} pow 2) rem &p_25519)"
            else:
                formula = names[expr]
            lines.append(f"let {name} = {formula} in")
            names[name] = name
        elif item := re.fullmatch(r"([PQ]\.[UW])\s*=\s*(t\d+)", statement):
            if item[1] in output:
                raise ValueError("repeated coordinate write")
            output[item[1]] = names[item[2]]
        else:
            raise ValueError("unsupported Dalek arithmetic statement " + statement)
    if tuple(output) != coords:
        raise ValueError("unexpected final coordinate writes")
    x, z, u, w = (output[c] for c in coords)
    return ("let dalek_source_step = new_definition\n"
            " `dalek_source_step (q:int) ((x:int,z:int),(u:int,w:int)) =\n    "
            + "\n    ".join(lines + [f"(({x},{z}),({u},{w}))`;;\n"])), cost


def translate_inverse(source):
    source = re.sub(r"//[^\n]*", "", source)
    chain = body(source, "fn pow22501(").strip()
    wrapper = body(source, "fn invert(").strip()
    steps, returned = chain.rsplit(";", 1)
    call, continuation = wrapper.split(";", 1)
    if compact(call) != "let(t19,t3)=self.pow22501()" or compact(returned) != "(t19,t3)":
        raise ValueError("changed inverse call boundary")
    tail, result = continuation.rsplit(";", 1)
    names = {"self": "base"}
    lines = ["let base = dalek_field_power z 1 in"]
    cost = Counter()
    for statement in (steps + ";" + tail).split(";"):
        m = re.fullmatch(r"let (t\d+)\s*=\s*(.+)", statement.strip())
        if not m or m[1] in names:
            raise ValueError("unsupported inverse operation: " + statement)
        name, expr = m.groups()
        if m := re.fullmatch(r"&?(\w+) \* &?(\w+)", expr):
            cost["mul"] += 1
            formula = f"({names[m[1]]} * {names[m[2]]}) MOD (2 EXP 255-19)"
        else:
            m = re.fullmatch(r"(\w+)((?:\.square\(\))+|\.pow2k\((\d+)\))", expr)
            if not m:
                raise ValueError("unsupported inverse power: " + expr)
            power = int(m[3]) if m[3] else m[2].count(".square()")
            if power == 0:
                raise ValueError("pow2k requires positive input")
            cost["square"] += power
            formula = f"({names[m[1]]} EXP (2 EXP {power})) MOD (2 EXP 255-19)"
        lines.append(f"let {name} = {formula} in")
        names[name] = name
    return ("let dalek_public_invert = new_definition\n `dalek_public_invert z =\n    "
            + "\n    ".join(lines + [names[result.strip()] + "`;;\n"])), cost


def extract(sources, rust):
    source = re.sub(r"//[^\n]*", "", sources[MONT])
    loop = body(source, "pub fn mul_bits_be(")
    # Recognize every operation around the translated field step. The zeroize
    # operation occurs after the last use of prev_bit in the calculation.
    required = """
    let affine_u = FieldElement::from_bytes(&self.0);
    let mut x0 = ProjectivePoint::identity();
    let mut x1 = ProjectivePoint { U: affine_u, W: FieldElement::ONE, };
    let mut prev_bit = false;
    for cur_bit in bits {
        let choice: u8 = (prev_bit ^ cur_bit) as u8;
        debug_assert!(choice == 0 || choice == 1);
        ProjectivePoint::conditional_swap(&mut x0,&mut x1,choice.into());
        differential_add_and_double(&mut x0,&mut x1,&affine_u);
        prev_bit = cur_bit;
    }
    ProjectivePoint::conditional_swap(&mut x0,&mut x1,Choice::from(prev_bit as u8));
    #[cfg(feature="zeroize")] prev_bit.zeroize();
    x0.as_affine()
    """
    if compact(loop) != compact(required):
        raise ValueError("changed public bit iterator or swap order")
    identity = body(body(source, "impl Identity for ProjectivePoint"), "fn identity()")
    if compact(identity) != "ProjectivePoint{U:FieldElement::ONE,W:FieldElement::ZERO,}":
        raise ValueError("changed projective identity")
    if compact(body(source, "pub fn as_affine(")) != "letu=&self.U*&self.W.invert();MontgomeryPoint(u.as_bytes())":
        raise ValueError("changed affine conversion")
    if compact(body(source, "pub const fn to_bytes(")) != "self.0":
        raise ValueError("changed output encoding")
    point_constant, = re.findall(r"const APLUS2_OVER_FOUR: FieldElement51\s*=\s*"
        r"FieldElement51::from_limbs\(\[(\d+), 0, 0, 0, 0\]\);", sources[CONSTANTS])
    caller = body(body(rust, "impl PublicProjection for Cofactor"), "fn project(")
    bits = re.fullmatch(r"MontgomeryPoint\(key\)\.mul_bits_be\(\[([a-z,]+)\]\.into_iter\(\)\)\.to_bytes\(\)", compact(caller))
    if not bits or any(b not in ("true", "false") for b in bits[1].split(",")):
        raise ValueError("unsupported public scalar call")
    schedule = bits[1].split(",")
    rounds = ["let dalek_public_pair = new_definition",
              " `dalek_public_pair q =", "    let p0 = ((&1:int,&0:int),(&q:int,&1:int)) in"]
    previous = "F"
    for i, bit in enumerate(schedule):
        current = "T" if bit == "true" else "F"
        rounds.append(f"    let p{i+1} = dalek_source_step (&q) (dalek_select_pair {previous} {current} p{i}) in")
        previous = current
    rounds.append(f"    dalek_select_pair F {previous} p{len(schedule)}`;;\n")
    step, round_cost = translate_step(source, int(point_constant))
    inverse, inverse_cost = translate_inverse(sources[FIELD])
    total = Counter({op: n * len(schedule) for op, n in round_cost.items()}) + inverse_cost
    total["mul"] += 1  # as_affine multiplies the numerator by the inverse denominator.
    cost = {"rounds": len(schedule), "conditional_point_pair_swaps": len(schedule) + 1,
            "one_round": dict(round_cost), "inversion": dict(inverse_cost), "total_field_operations": dict(total)}
    return step + "\n" + "\n".join(rounds) + inverse, cost
