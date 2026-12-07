"""Translate the actual tokenizer's five byte-step spec functions to bounded SMT sequences."""

import re

from first_max_machine import app, bv
from kv_lifetime_machine import require


# Each value in these expressions is a u8 or small natural. Unsigned 64-bit
# arithmetic is exact on the translated steps (length <= 6 and byte <= 255).
# A sequence stores its length and its six byte lanes, little endian, padded
# with zeros. All intermediate concatenations fit: at most two replacements.
PRELUDE = """
(define-sort N () (_ BitVec 64))
(declare-datatypes () ((Bytes (seq6 (len N) (lanes (_ BitVec 48))))))
(declare-datatypes () ((Step (pair (pending Bytes) (emitted Bytes)))))
(define-fun empty () Bytes (seq6 (_ bv0 64) (_ bv0 48)))
(define-fun one ((a N)) Bytes (seq6 (_ bv1 64) ((_ zero_extend 40) ((_ extract 7 0) a))))
(define-fun joinseq ((a Bytes) (b Bytes)) Bytes
 (seq6 (bvadd (len a) (len b))
       (bvor (lanes a) (bvshl (lanes b) (bvmul (_ bv8 48) ((_ extract 47 0) (len a)))))))
(define-fun at ((a Bytes) (i N)) N
 ((_ zero_extend 56) ((_ extract 7 0) (bvlshr (lanes a) (bvmul (_ bv8 48) ((_ extract 47 0) i))))))
"""


class Expression:
    def __init__(self, source):
        tokens = re.findall(
            r"0x[0-9a-f]+(?:u8)?|\w+|::|<=|>=|==|!=|&&|\|\||[^\s]", source
        )
        self.tokens, self.i = tokens, 0

    def pop(self, expected=None):
        actual = self.tokens[self.i]
        require(
            expected is None or actual == expected, f"expected {expected}, got {actual}"
        )
        self.i += 1
        return actual

    def at(self, tok):
        return self.i < len(self.tokens) and self.tokens[self.i] == tok

    def args(self, end):
        items = []
        if not self.at(end):
            items.append(self.expr())
            while self.at(","):
                self.pop(",")
                items.append(self.expr())
        self.pop(end)
        return items

    def expr(self, precedence=0):
        t = self.pop()
        if t == "if":
            cond = self.expr()
            self.pop("{")
            yes = self.expr()
            self.pop("}")
            self.pop("else")
            if self.at("if"):
                no = self.expr()
            else:
                self.pop("{")
                no = self.expr()
                self.pop("}")
            term = app("ite", cond, yes, no)
        elif t == "(":
            vals = self.args(")")
            require(len(vals) in (1, 2), "unexpected tuple arity")
            term = app("pair", *vals) if len(vals) == 2 else vals[0]
        elif t == "seq":
            self.pop("!")
            self.pop("[")
            vals = self.args("]")
            term = "empty"
            for v in vals:
                term = app("joinseq", term, app("one", v))
        elif t == "Seq":
            for s in ("::", "empty", "(", ")"):
                self.pop(s)
            term = "empty"
        elif t.isdigit() or t.startswith("0x"):
            term = bv(int(t.removesuffix("u8"), 0))
        elif self.at("("):
            require(
                t in ("width", "continuation", "initial", "replacement"),
                "unknown source function",
            )
            self.pop("(")
            vals = self.args(")")
            term = app("src_" + t, *vals) if vals else "src_" + t
        else:
            require(
                t in ("first", "position", "b", "byte", "p"),
                "unknown source variable " + t,
            )
            term = t
        while self.at(".") or self.at("["):
            if self.at("["):
                self.pop("[")
                index = self.expr()
                self.pop("]")
                term = app("at", term, index)
            else:
                self.pop(".")
                selector = self.pop()
                if selector in ("0", "1"):
                    term = app(("pending", "emitted")[int(selector)], term)
                elif selector == "len":
                    self.pop("(")
                    self.pop(")")
                    term = app("len", term)
                else:
                    require(selector == "push", "unknown sequence method")
                    self.pop("(")
                    item = self.expr()
                    self.pop(")")
                    term = app("joinseq", term, app("one", item))
        operators = {
            "||": (1, "or"),
            "&&": (2, "and"),
            "==": (3, "="),
            "!=": (3, "distinct"),
            "<": (3, "bvult"),
            "<=": (3, "bvule"),
            ">=": (3, "bvuge"),
            "+": (4, "bvadd"),
        }
        previous_order = None
        while self.i < len(self.tokens) and self.tokens[self.i] in operators:
            level, op = operators[self.tokens[self.i]]
            if level < precedence:
                break
            self.pop()
            right = self.expr(level + 1)
            # The sole sequence addition in byte_step is replacement() + initial(byte).1.
            if op == "bvadd" and term == "src_replacement":
                op = "joinseq"
            if op in ("bvult", "bvule", "bvuge"):
                # Verus chains a <= b <= c as a <= b && b <= c.
                if previous_order is None:
                    term = app(op, term, right)
                else:
                    term = app("and", term, app(op, previous_order, right))
                previous_order = right
            else:
                term = app(op, term, right)
                previous_order = None
        return term


def source_model(text):
    text = re.sub(r"//[^\n]*", "", text)
    out = PRELUDE
    for name, params, result in (
        ("replacement", [], "Bytes"),
        ("width", [("b", "N")], "N"),
        ("continuation", [("first", "N"), ("position", "N"), ("byte", "N")], "Bool"),
        ("initial", [("byte", "N")], "Step"),
        ("byte_step", [("p", "Bytes"), ("byte", "N")], "Step"),
    ):
        signature = "pub open spec fn " + name + "("
        start = text.index("{", text.index(signature)) + 1
        end = start
        depth = 1
        while depth:
            depth += (text[end] == "{") - (text[end] == "}")
            end += 1
        parsed = Expression(text[start : end - 1])
        body = parsed.expr()
        require(
            parsed.i == len(parsed.tokens),
            "source expression not completely translated",
        )
        args = " ".join(f"({n} {s})" for n, s in params)
        out += f"(define-fun src_{name} ({args}) {result} {body})\n"
    return out
