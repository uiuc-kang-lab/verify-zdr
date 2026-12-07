"""Translate the production leading/continuation rules and the checked first-error decision."""

import re

from check_decoder import HERE, ROOT
from first_max_machine import app, bv
from kv_lifetime_machine import require
from utf8_byte_source import Expression


def declaration(text, name):
    start = text.index("pub open spec fn " + name + "(")
    begin = text.index("{", start)
    depth = 1
    end = begin + 1
    while depth:
        depth += (text[end] == "{") - (text[end] == "}")
        end += 1
    return text[start:end], text[begin + 1 : end - 1]


def production():
    src = (ROOT / "src/tokenizer_decode.rs").read_text()
    return {n: declaration(src, n) for n in ("width", "continuation")}


def grammar():
    result = []
    for name, (_, body) in production().items():
        expr = Expression(body)
        value = expr.expr()
        require(expr.i == len(expr.tokens), "unconsumed production scalar grammar")
        args = " ".join(
            f"({n} (_ BitVec 64))"
            for n in (["b"] if name == "width" else ["first", "position", "byte"])
        )
        returns = "(_ BitVec 64)" if name == "width" else "Bool"
        result.append(f"(define-fun src_{name} ({args}) {returns} {value})")
    # The native checker and strict Verus sequence induction use these same
    # ordered tests. Parse the complete decision body, including each return.
    _, body = declaration((HERE / "input_utf8_induction.rs").read_text(), "decision")
    groups = re.fullmatch(
        r"\s*((?:\s*(?:else\s+)?if\s+[^{}]+\{\s*\d+\s*\})+)\s*else\s*\{\s*(\d+)\s*\}\s*",
        body,
    )
    require(groups is not None, "unsupported first-error decision")
    fallback = bv(int(groups[2]))
    for test, num in reversed(re.findall(r"if\s+([^{}]+)\{\s*(\d+)\s*\}", groups[1])):
        test = test.strip()
        if not_prefix := re.fullmatch(r"!(second|third|fourth)", test):
            cond = app("not", not_prefix[1])
        else:
            p = re.fullmatch(r"(width|remaining) (==|<) (\d+)", test)
            require(p is not None, "unsupported scalar predicate " + test)
            cond = app("=" if p[2] == "==" else "bvult", p[1], bv(int(p[3])))
        fallback = app("ite", cond, bv(int(num)), fallback)
    result.append(
        "(define-fun decision ((width (_ BitVec 64)) (remaining (_ BitVec 64)) (second Bool) (third Bool) (fourth Bool)) (_ BitVec 64) "
        + fallback
        + ")"
    )
    return "\n".join(result)
