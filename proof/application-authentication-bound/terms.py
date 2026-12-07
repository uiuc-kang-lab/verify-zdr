"""Instantiate the verified monomial evaluator with the two printed receive bounds."""
import json
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
COST = HERE.parent / "packet-authentication-cost"


def generate():
    api = runpy.run_path(str(COST / "cost.py"))
    ledger = (COST / "conclusions.json").read_text()
    if api["text_hash"](ledger) != api["PIN"]:
        raise ValueError("changed CryptoVerif query conclusions")
    entries = json.loads(ledger)["queries"]
    risk = api["risk"]
    out = ["use vstd::prelude::*;", "use crate::packet_math::{self as m,Term};", "verus! {"]
    for query, name in (("initiator_receives", "response"), ("responder_receives", "request")):
        calls, terms = risk.flatten(entries[query]["bound"])
        rows = []
        for coefficient, powers, leaf in terms:
            factors = ",".join(f"({index}nat,{exponent}nat)" for index, exponent in powers)
            rows.append(f"Term{{coefficient:{coefficient}nat, powers:seq![{factors}], leaf:{leaf}nat}}")
        out += [f"#[verifier::opaque] pub open spec fn {name}()->Seq<Term>{{",
                "seq![" + ",\n".join(rows) + "]}",
                f"pub proof fn {name}_wf(n:nat,k:nat)",
                f"requires n>={len(risk.COUNTS)}, k>={len(calls)}, ensures m::wf({name}(),n,k),",
                "{", f"    reveal({name});", f"    let ts={name}();",
                "    assert forall|i:int| 0<=i<ts.len() implies ({",
                "        let t=#[trigger] ts[i]; t.leaf<k && m::factors_valid(t.powers,n)",
                "    }) by {",
                "        " + " else ".join(f"if i=={i} {{assert(ts[i]==ts[{i}]);}}" for i in range(len(rows))),
                "    }", "}"]
    return "\n".join([*out, "}", ""])
