#!/usr/bin/env python3
"""Instantiate the interleaved V2 theorem with its own CryptoVerif polynomial."""
import hashlib
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

from check_interleaved import HERE, IDEAL, ROOT, SOURCES, base, source_tree, stage
from issued_game import generate, once
import packet_advantage_instance as instance
import packet_advantage_inputs as risk

GAME = HERE/"issued-game-evidence.json"
MIXED = HERE/"interleaved-evidence.json"
ARITHMETIC = IDEAL/"packet_advantage_arithmetic.rs"


def article(work, bound):
    module = work/"proof"/HERE.name
    module.mkdir(parents=True)
    (module.parent/IDEAL.name).symlink_to(IDEAL,target_is_directory=True)
    (work/"tee").symlink_to(ROOT/"tee",target_is_directory=True)
    for name in SOURCES:
        shutil.copyfile(HERE/name,module/name)
    expression = instance.generate({"bit_secrecy":bound})
    # The issued-game collision polynomial contains a product of two squares.
    # Supply the associativity step to the existing statement generator.
    factor = "assert(product(p,q)==q[4]*q[4]*q[9]*q[9]);"
    expression = once(expression,factor,
        "assert((q[4]*q[4])*(q[9]*q[9])==q[4]*q[4]*q[9]*q[9]) by(nonlinear_arith);\n"+factor)
    (module/"expression.rs").write_text(expression)
    shutil.copyfile(ARITHMETIC,module/ARITHMETIC.name)
    shutil.copyfile(HERE/"issued_application.rs.in",module/"issued_application.rs")
    with (module/"interleaved_game.rs").open("a") as target:
        target.write('\ninclude!("issued_application.rs");\n')
    entry = module/"interleaved.rs"
    with entry.open("a") as target:
        target.write('\ninclude!("packet_advantage_arithmetic.rs");\ninclude!("expression.rs");\n')
    return entry, expression


def controls(flags,entry,work):
    path = entry.parent/"issued_application.rs"
    positive = path.read_text()
    rejected = {}
    changes = {
        "omit_reverse_reduction": ("&&& signed(guess(y,x,w),guess(x,y,w),w,issued_expression::reported(reverse.counts,reverse.nums),reverse.den)", "&&& true"),
        "discard_issuer_game_cost": ("x<=y+l+e+r && y<=x+l+e+r", "x<=y+l+r && y<=x+l+r"),
    }
    for name,(old,new) in changes.items():
        if positive.count(old)!=1:
            raise ValueError("ambiguous theorem control: "+name)
        try:
            path.write_text(positive.replace(old,new))
            status,log = base.checked([*flags,"--verify-only-module","interleaved_game",
                                       "--verify-function","issued_application_bound",entry],work)
        finally:
            path.write_text(positive)
        error = re.search(r"^error: (postcondition not satisfied|precondition not satisfied)",log,re.M)
        if (not status or not error or "issued_application.rs:" not in log
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
                or re.search(r"error\[E|rlimit|resource limit|timed? ?out|internal error",log,re.I)):
            raise ValueError(f"missing arithmetic rejection for {name}\n{log[-1300:]}")
        rejected[name] = error[1]
    return rejected


def replay(work):
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    mixed = json.loads(MIXED.read_bytes())
    game = json.loads(GAME.read_bytes())
    if (base.sha(MIXED) != "06d8282e991937227a5c2dd2205b0f7640b7c95ec0cf95c1efbdb6f7fd5dafae"
            or any(base.sha(ROOT/n) != h for n,h in mixed["inputs_sha256"].items())
            or any(base.sha(verus.parent/n) != h for n,h in mixed["tools_sha256"].items())
            or base.sha(GAME) != "bf761c1107fa20f700300c7ed8c758322f34502c604937d9d189196a507e9f47"
            or game["game_sha256"] != hashlib.sha256(generate().encode()).hexdigest()
            or any(base.sha(ROOT/n) != h for n,h in game["source_sha256"].items())):
        raise ValueError("different issued game, interleaved theorem or verifier")
    stage(work)
    if source_tree(work/"src")!=mixed["staged_boundary_source_tree_sha256"]:
        raise ValueError("different measured service proof")
    bound = game["computational_bounds"]["bit_secrecy"]
    calls, terms = risk.flatten(bound)
    entry, expression = article(work,bound)
    flags = [verus,"--crate-type","lib","--triggers-mode","silent","--num-threads","4","--rlimit","60",
             "--out-dir",work,"-L",f"dependency={work}"]
    imports, counts = [], {}
    for name,path in [("confined_boundary",work/"src/lib.rs"),("query_driver",work/"query_driver.rs")]:
        vir = work/(name+".vir")
        counts[name] = base.strict([*flags,"--no-cheating","--compile","--crate-name",name,"--export",vir,path],work)
        if counts[name] != mixed["strict_verified"][name]:
            raise ValueError("different predecessor coverage "+name)
        imports += ["--extern",f"{name}={work}/lib{name}.rlib","--import",f"{name}={vir}"]
    main = [*flags,*imports,"--crate-name","v2_issued_application"]
    counts["application_and_arithmetic"] = base.strict([*main,"--no-cheating",entry],work)
    negatives = controls(main,entry,work)
    inputs = [Path(__file__),HERE/"issued_application.rs.in",MIXED,GAME,ARITHMETIC,Path(instance.__file__),Path(risk.__file__),
              Path(risk.resources.__file__)]
    return {"strict_verified":counts,"semantic_controls":negatives,"expression_sha256":hashlib.sha256(expression.encode()).hexdigest(),
            "outer_count_order":risk.COUNTS,"primitive_leaves_in_order":calls,"monomials":len(terms),
            "symbolic_bound_sha256":hashlib.sha256(bound.encode()).hexdigest(),"tools_sha256":mixed["tools_sha256"],
            "source_sha256":{str(p.relative_to(ROOT)):base.sha(p) for p in inputs}}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp)),indent=2,sort_keys=True))
