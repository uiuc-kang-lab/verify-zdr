"""Build closed HOL Light theorems from field operations at native call sites."""
import hashlib
import importlib.util
from itertools import product
from pathlib import Path

HERE = Path(__file__).resolve().parent
SHARED = HERE.parent / "client-p384-point-double/algebra.py"
spec = importlib.util.spec_from_file_location("p384_group_replay", SHARED)
shared = importlib.util.module_from_spec(spec)
spec.loader.exec_module(shared)

THEOREMS = ["LINKED_ADD_REFLECT", "LINKED_ADD_SIGN_DECODE", "LINKED_ADD_CHORD_GROUP",
            "LINKED_ADD_SELECTED", "LINKED_ADD_INFINITY", "LINKED_ADD_EQUAL",
            "LINKED_ADD_OPPOSITE", "P384_ODD_FIELD_HALF", "LINKED_ADD_CODING_HALF"]


def trace_article(rows):
    articles, labels, programs = [], [], {}
    for za, zb in product((False, True), repeat=2):
        matches = [rows[".".join(map(str, (branch, za, zb, alias)))]["program"]
                   for branch in ("generic_zero", "generic_even", "generic_odd")
                   for alias in ("separate", "left", "right")]
        program = matches[0]
        if any(p != program for p in matches):
            raise ValueError("alias or encoded numerator parity changed the field program")
        kind = "".join("1" if u else "0" for u in (za, zb))
        programs[kind] = program
        fun = "decoded_native_add_" + kind
        name = "LINKED_P384_ADD_TRACE_" + kind
        steps = []
        for i, (op, *args) in enumerate(program["steps"]):
            if op == "copy":
                value, = args
            elif op in ("mul", "add", "sub"):
                a, b = args
                value = f"ring_{op} f {a} {b}"
            elif op == "half":
                a, = args
                value = f"ring_div f {a} (ring_of_num f 2)"
            elif op == "double":
                a, = args
                value = f"ring_add f {a} {a}"
            else:
                raise ValueError("unknown field operation " + op)
            steps.append(f"let v{i} = {value} in")
        output = ",".join(program["result"])
        premises = ["field f", "jacobian_point f (x,y,z)", "jacobian_point f (u,v,w)"]
        if za:
            premises.append("z = ring_1 f")
        if zb:
            premises.append("w = ring_1 f")
        hypotheses = " /\\ ".join(premises)
        articles.append(f"let {fun} = new_definition `{fun} (f:A ring) (x,y,z) (u,v,w) = "
                        + " ".join(steps) + f" ({output})`;;\n"
                        + f"let {name} = prove (`!(f:A ring) x y z u v w. {hypotheses} "
                        + f"==> {fun} f (x,y,z) (u,v,w) = linked_add_finite f (x,y,z) (u,v,w)`,\n"
                        + "  REPEAT GEN_TAC THEN REWRITE_TAC[jacobian_point] THEN STRIP_TAC THEN "
                        + f"ASM_REWRITE_TAC[{fun};linked_add_finite;LET_DEF;LET_END_DEF;PAIR_EQ] THEN FIELD_TAC);;\n"
                        + f'if hyp {name} <> [] || frees(concl {name}) <> [] then failwith "open trace theorem";;')
        labels.append(name)
    return "\n".join(articles), labels, programs


def kernel(args, rows):
    traces, labels, programs = trace_article(rows)
    marker = "P384_NATIVE_ADD_TRACES_CLOSED"
    body = ((HERE / "group.ml").read_text() + "\n" + traces
            + f'\nHol_lib.check_axioms ();; print_endline "{marker}";;\n')
    count = shared.execute_article(args, body, marker)
    return {"stock_source_files": count, "original_group_theorem": "WEIERSTRASS_OF_JACOBIAN_ADD_UNEXCEPTIONAL",
            "closed_theorems": THEOREMS + labels, "article_sha256": hashlib.sha256(body.encode()).hexdigest(),
            "native_chord_programs": programs}
