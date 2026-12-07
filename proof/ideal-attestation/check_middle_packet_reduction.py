"""Verify the executable middle packet reduction on the joint application law."""
import argparse
import json
from math import prod
import os
import re
from pathlib import Path
import shutil
import tempfile

import check_joint_header_callback_bound as joint
import check_packet_environment as packet
import check_packet_advantage_bound as advantage
import packet_advantage_inputs as risk
import packet_advantage_instance as generated

HERE, ROOT = joint.HERE, joint.ROOT
ARTICLE = HERE / "middle_packet_reduction.rs"
MACHINE = HERE / "middle_packet_machine.rs"
INSTANCE = HERE / "middle_packet_instance.rs"
VECTORS = HERE / "middle_packet_reduction_vectors.rs"
PINS = {
    packet.PACKETS / "packet_advantage_bound_evidence.json": "6b051f9173000e6a8e2baba35617d8eac1ab6ab0c89763d7741ddf399695b981",
    advantage.MATH_RECEIPT: advantage.MATH_PIN,
    HERE / "joint_header_callback_bound_evidence.json": "fbbfcd8ce4df5b371377680c5bd93a07d8f860fdcb3235f7c93e77195aa539e8",
    HERE / "packet_environment_evidence.json": "c71668c3cace4b854262d9f3d526e0bc900fd3e924b7e9f16ed989bb9cf03670",
}


def stage(work):
    entry, _ = joint.stage(work)
    for source in (packet.MAIN, packet.ARGUMENTS, packet.WITNESS, ARTICLE, MACHINE, INSTANCE, advantage.MATH):
        shutil.copyfile(source, entry.with_name(source.name))
    expression = generated.generate(risk.resources.underlying())
    entry.with_name("checked_packet_expression.rs").write_text(expression)
    with entry.open("a") as dst:
        dst.write('\nextern crate self as joint_game;\n#[path="packet_environment.rs"] pub mod packet_environment;\ninclude!("middle_packet_reduction.rs");\ninclude!("middle_packet_machine.rs");\ninclude!("packet_advantage_arithmetic.rs");\ninclude!("checked_packet_expression.rs");\ninclude!("middle_packet_instance.rs");\n')
    return entry,entry.with_name(ARTICLE.name)


def driver(work, verus):
    source=work/"query_driver.rs"
    packet.stage_driver(source)
    pin=json.loads((HERE/"packet_environment_evidence.json").read_bytes())
    packet.checked(source,pin["staged_driver_sha256"])
    return packet.strict([verus,"--crate-type","lib","--crate-name","query_driver","--num-threads","1",
                         "--triggers-mode","silent","--no-cheating","--compile","--export",work/"query_driver.vir",
                         "--out-dir",work,source],work)


def flags(work,verus):
    args=joint.flags(work,verus)
    args[args.index("--crate-name")+1]="middle_packet_reduction"
    return [*args,"--extern",f"query_driver={work}/libquery_driver.rlib","--import",f"query_driver={work}/query_driver.vir"]


def parents(v):
    joint.parents(v)
    rows = {}
    for path, digest in PINS.items():
        packet.checked(path, digest)
        data = json.loads(path.read_bytes())
        rows[path.name] = data
        for field in ("inputs_sha256", "parents_sha256"):
            for name, pin in data.get(field, {}).items():
                packet.checked(ROOT / name, pin)
        for name, pin in data["tools_sha256"].items():
            packet.checked(v.parent / name, pin)
    game = risk.resources.underlying()
    source = "".join(packet.generate().split())
    for name, args in packet.INPUTS.items():
        if source.count(f"in({name},{args})") != 1:
            raise ValueError("changed typed packet input "+name)
    expected = rows["packet_advantage_bound_evidence.json"]
    compact = [risk.resources.PORTS[name[1:]][0] for name in risk.COUNTS[:-3]]
    proc = INSTANCE.read_text().split("pub open spec fn port(", 1)[1].split("pub open spec fn counts", 1)[0]
    if (tuple(expected["outer_variables"]) != risk.COUNTS or risk.COUNTS[-3:] != ("n_C", "n_M", "n_S")
            or re.findall(r"Input::(\w+)", proc) != compact or len(compact) != 7
            or re.findall(r"if i==(\d+) \{Input::(\w+)", proc) != list(zip(map(str,range(6)),compact[:6]))):
        raise ValueError("different expression resource order")
    return rows, game


CASES = (
    (ARTICLE, "packet_reduction", "*invoke", "ignore_secret_word", "self.inner.invoke(call,address,args,word)",
     "self.inner.invoke(call,address,args,_coin)"),
    (ARTICLE, "packet_reduction", "*from_fair_bits", "expose_future_bits",
     "let prefix=&bits[..end];", "let prefix=bits;"),
    (ARTICLE, "packet_reduction", "*sampled_run", "drop_final_complement", "port,coins,flip);", "port,coins,false);"),
    (ARTICLE, "packet_reduction", "*separate", "discard_local_setup_weight",
     "trial_sampling::copies(pushforward(secret,|s:Seed<G>|(l,s)),w)",
     "trial_sampling::copies(pushforward(secret,|s:Seed<G>|(l,s)),1)"),
    (ARTICLE, "packet_reduction", "*observer_mass", "sample_different_local_coin",
     "((self.draw)(z.0,i,p),0u64)", "(0u64,0u64)"),
    (ARTICLE, "packet_reduction", "*channel_budget", "measure_only_first_game",
     "if x>y{x}else{y}})", "x})"),
    (MACHINE, "packet_machine", "*receive", "lose_addressed_reply", "self.events.push(v);", "self.events.push(0);"),
    (INSTANCE, "packet_instance", "*signed_bound", "drop_reverse_cv_inequality",
     "&&& signed(b,a,w,reported(r.counts,r.nums),r.den)", "&&& true"),
    (INSTANCE, "packet_instance", "*application", "omit_packet_allowance",
     "left.limit(set,h.rounds)+allowance(w,c)+right.limit(set,h.rounds)",
     "left.limit(set,h.rounds)+right.limit(set,h.rounds)"),
    (INSTANCE, "packet_instance", "*uniform", "no_message_slot",
     "else if i==8 {1nat} else {query_driver::positive(query_driver::client_cap(d.e as nat,d.c as nat))})\n}\npub proof fn uniform",
     "else if i==8 {0nat} else {query_driver::positive(query_driver::client_cap(d.e as nat,d.c as nat))})\n}\npub proof fn uniform"),
)


def controls(w, v, entry):
    base = [arg for arg in flags(w,v) if arg != "--no-cheating"]
    results = {}
    for source, mod, method, name, before, after in CASES:
        path = entry.with_name(source.name)
        original = path.read_text()
        if original.count(before) != 1:
            raise ValueError("ambiguous control "+name)
        path.write_text(original.replace(before, after))
        try:
            rc, log = packet.capture([*base, "--verify-only-module", mod, "--verify-function", method, entry], w, ok=False)
        finally:
            path.write_text(original)
        failure = re.search(r"^error: (assertion failed|precondition not satisfied|postcondition not satisfied)$", log, re.M)
        if (not rc or not failure or source.name+":" not in log
                or not re.search(r"^verification results:: \d+ verified, [1-9]\d* errors?\b", log, re.M)
                or re.search(r"error\[E|resource limit|rlimit|timed? ?out|internal error", log, re.I)):
            raise ValueError("control failed to reach its semantic obligation: "+name+"\n"+log)
        results[name] = failure[1]
    return results


def vector_runs(w, v):
    with tempfile.TemporaryDirectory(prefix="middle-packet-exe-", dir=os.getenv("ZDR_EXEC_TMP", "/tmp")) as t:
        binary = Path(t) / "run"
        packet.capture(["rustc", "--edition=2021", "-C", "opt-level=s", "-C", "strip=symbols",
                        "-L", f"dependency={w}", "-L", f"dependency={v.parent}",
                        "--extern", f"middle_packet_reduction={w}/libmiddle_packet_reduction.rlib",
                        "--extern", f"query_driver={w}/libquery_driver.rlib", VECTORS, "-o", binary], w)
        _, out = packet.capture([binary], w)
    expected = ["W=768 real=512 dummy=256 correct=512 complement=1024",
                "weighted orientation runs=6064 silent forwarded context=1"]
    if out.strip().splitlines() != expected:
        raise ValueError("wrong independent weighted experiment\n"+out)
    return expected


def fixture_allowance(game):
    # The fixture charges only setup ports. Evaluate the frozen polynomial on
    # that vector and an explicitly illustrative leaf assignment.
    calls, terms = risk.flatten(game["bit_secrecy"])
    counts = [0] * 7 + [1, 1, 1]
    nums = [int(call == "P_hash(time_13)") for call in calls]
    den = 6
    num = sum(k * prod(counts[j]**exp for j,exp in powers) * nums[leaf]
              for k,powers,leaf in terms)
    w, a, b = 768, 512, 1024
    allowance = min(w, w*num//den)
    if (num,allowance) != (2,256) or max(a,b) != w+allowance or abs(a-b)*den != 2*w*num:
        raise ValueError("incorrect selected signed fixture allowance")
    return {"counts": counts, "leaf": "P_hash(time_13)", "leaf_numerator": 1, "denominator": den,
            "reported_numerator": num, "mass": w, "allowance": allowance}


def finish(w, v, counts, query_count):
    saved, game = parents(v)
    previous = saved["joint_header_callback_bound_evidence.json"]
    if counts != previous["strict_addressed_prerequisites"]:
        raise ValueError("different joint application imports")
    if query_count != saved["packet_environment_evidence.json"]["strict_verified"]["query_driver"]:
        raise ValueError("different executable query driver")
    entry, _ = stage(w/"join")
    pin = saved["packet_advantage_bound_evidence.json"]["generated_statement_sha256"]
    packet.checked(entry.with_name("checked_packet_expression.rs"), pin)
    n = packet.strict([*flags(w,v), "--no-cheating", "--compile", "--out-dir", w, entry], w)
    live = vector_runs(w,v)
    neg = controls(w,v,entry)
    return evidence(w,counts,query_count,n,live,neg,saved,game)


def evidence(w,counts,query_count,n,live,neg,saved,game):
    inputs = (Path(__file__).resolve(), ARTICLE, MACHINE, INSTANCE, VECTORS, Path(joint.__file__),
              Path(packet.__file__), Path(generated.__file__), Path(risk.__file__), Path(risk.resources.__file__),
              advantage.MATH, packet.MAIN, packet.ARGUMENTS, packet.WITNESS, packet.SCHEDULE)
    return {"parents_sha256": {str(p.relative_to(ROOT)): d for p,d in PINS.items()},
            "inputs_sha256": {str(p.relative_to(ROOT)): packet.sha(p) for p in inputs},
            "tools_sha256": saved["joint_header_callback_bound_evidence.json"]["tools_sha256"],
            "staged_experiment_sha256": joint.staged_sources(w/"join"),
            "selected_game_sha256": game["game_sha256"], "outer_variables": list(risk.COUNTS),
            "strict_addressed_prerequisites": counts, "strict_query_driver": query_count,
            "strict_packet_application": n, "semantic_controls": neg, "vectors": live,
            "illustrative_fixture_allowance": fixture_allowance(game)}


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--verus", type=Path, default=os.getenv("ZDR_VERUS"))
    args = cli.parse_args()
    if not args.verus:
        cli.error("supply --verus or ZDR_VERUS")
    with tempfile.TemporaryDirectory(prefix="middle-packet-reduction-") as folder:
        w = Path(folder)
        v = args.verus.resolve()
        parents(v)
        result = finish(w,v,joint.dependencies(w,v),driver(w,v))
    print(json.dumps(result, indent=2, sort_keys=True))
