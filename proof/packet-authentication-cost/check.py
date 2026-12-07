"""Replay both packet correspondences and check their resource and event-mass arithmetic."""
import argparse
from copy import deepcopy
from fractions import Fraction
import json
import os
from pathlib import Path
import re
import shutil
import tempfile

import conclusion as c
import cost
from polynomial import solver_check
from check_executable_observer import sha, strict, capture

ROOT,HERE,PACKETS=c.ROOT,c.HERE,c.PACKETS
PARENTS={
    "proof/noise-packets/length-dummy-evidence.json": c.risk.resources.RECEIPT_SHA,
    "proof/noise-packets/query-driver-evidence.json":
        "ccc763ce1b36ae09b8f0bb7824bb48aa03a98eade48e956aa6b626a9d81375e2",
    "proof/noise-packets/application_call_budget_evidence.json":
        "7720de6c19ffc125015075e26eb3da84c745f0901dce245f25f53c12c03f370f",
    "proof/ideal-attestation/packet_advantage_arithmetic_evidence.json":
        "db1d975d780997f78558231c8d32776fcdbff01c2ff604504f52aa01df8fa9a4",
}
MATH=ROOT/"proof/ideal-attestation/packet_advantage_arithmetic.rs"
BOUNDARY=ROOT/"tee/boundary/src/lib.rs"


def reject(action,detail):
    try:
        action()
    except ValueError as exc:
        if detail not in str(exc):
            raise ValueError("incorrect control failure: "+str(exc)) from exc
        return detail
    raise ValueError("control unexpectedly succeeded: "+detail)


def game(work,saved):
    tool=c.cv.GAME.noise.TOOL
    lib=c.cv.GAME.noise.LIBRARY
    if sha(tool)!=saved["tool_sha256"] or sha(lib)!=saved["library_sha256"]:
        raise ValueError("changed CryptoVerif binary or library")
    g=c.risk.resources.generate()
    c.interface(g)
    outputs=[]
    for name in ("first","second"):
        d=work/name
        d.mkdir()
        model=d/"game.cv"
        model.write_text(g)
        if sha(model)!=saved["game_sha256"]:
            raise ValueError("changed packet game")
        capture([tool,"-lib",lib.with_suffix(""),"-o",d,"-oproof",d/"proof.txt",model],d)
        transcript=(d/"proof.txt").read_text()
        ledger=c.extract(transcript,saved)
        if c.render(ledger)!=cost.CONCLUSIONS.read_text() or sha(cost.CONCLUSIONS)!=cost.PIN:
            raise ValueError("different receive result or cost")
        outputs.append(ledger)
    if outputs[0]!=outputs[1]:
        raise ValueError("different reproduction")
    return ledger,transcript,g


def controls(transcript,g,saved,ledger):
    a,b=c.QUERIES
    originals={k:ledger["queries"][k]["bound"] for k in (a,b)}
    def alter(q,old,new):
        line=next(row for row in transcript.splitlines() if row.startswith("RESULT Proved ")
                  and c.cv.GAME.TARGETS[q]+" up to probability " in row)
        if old not in line:
            raise ValueError("control anchor changed")
        return c.extract(transcript.replace(line,line.replace(old,new,1)),saved)
    return {
        "swap_direction_cost":reject(lambda:alter(a,originals[a],originals[b]),"changed binder, direction, or probability"),
        "substitute_secrecy":reject(lambda:alter(b,originals[b],saved["bit_secrecy"]),"changed binder, direction, or probability"),
        "unbind_plaintext":reject(lambda:alter(a,"forall plaintext, ciphertext","forall ciphertext"),"changed binder, direction, or probability"),
        "wrong_send_role":reject(lambda:alter(b,"sent_msg_initiator(","sent_msg_responder("),"Unexpected or duplicate proof query"),
        "swap_receive_event_bytes":reject(lambda:c.interface(g.replace(
            "T_i_send, T_i_recv, counter_rcvd, ciphertext_data_rcvd, plaintext_data_rcvd);",
            "T_i_send, T_i_recv, counter_rcvd, plaintext_data_rcvd, ciphertext_data_rcvd);",1)),"different event site"),
        "drop_receive_guard":reject(lambda:c.interface(g.replace("if counter_rcvd <> counter_0","if counter_rcvd = counter_0")),
                                    "different event scope"),
    }


def arithmetic(work,verus,boundary_count=None):
    flags=[verus,"--crate-type","lib","--num-threads","1","--triggers-mode","silent","--out-dir",work]
    if boundary_count is None:
        boundary_count=strict([*flags,"--no-cheating","--compile","--crate-name","confined_boundary",
                               "--export",work/"boundary.vir",BOUNDARY],work)
    flags += ["--import",f"confined_boundary={work}/boundary.vir","--extern",f"confined_boundary={work}/libconfined_boundary.rlib"]
    shutil.copy(MATH,work/MATH.name)
    path=work/"tickets.rs"
    shutil.copy(HERE/"tickets.rs",path)
    entry=work/"entry.rs"
    entry.write_text('mod packet_advantage_arithmetic;\npub use packet_advantage_arithmetic::packet_math;\ninclude!("tickets.rs");\n')
    count=strict([*flags,"--no-cheating",entry],work)
    old="bad*actual.den <= w*actual.numerator(terms)"
    original=path.read_text()
    if original.count(old)!=1:
        raise ValueError("changed control anchor")
    path.write_text(original.replace(old,"true"))
    try:
        rc,log=capture([*flags,"--verify-only-module","auth_tickets","--verify-function","*failure_mass",entry],work,ok=False)
        diagnostic=re.search(r"^error: (assertion failed|requires not satisfied)$",log,re.M)
        if (not rc or "tickets.rs:" not in log or not diagnostic
            or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
            or re.search(r"error\[E|resource limit|rlimit|timed? ?out|internal error",log,re.I)):
            raise ValueError("wrong event-law control failure: "+log)
    finally:
        path.write_text(original)
    return {"strict_boundary":boundary_count,"strict_event_arithmetic":count,
            "remove_correspondence_probability_premise":diagnostic[1]}


def examples():
    results={}
    for key in c.QUERIES:
        source=cost.template(key,1,2,6)
        for v in source["primitive_upper"].values():
            v.update(upper="0",basis="synthetic rational arithmetic fixture")
        source["hashoutput_cardinality"]={"lower":17,"basis":"synthetic arithmetic fixture"}
        b=cost.risk_upper(source)
        if b!=Fraction(2,17):
            raise ValueError("incorrect reciprocal calculation")
        observed=[cost.evaluate(source,w)["failure_tickets_upper"] for w in (1,8,9,17,34,35)]
        if observed!=[0,0,1,2,4,4]:
            raise ValueError("incorrect rounded ticket bounds")
        # A bound greater than one still limits bad traces to the total mass.
        capped=deepcopy(source)
        capped["primitive_upper"]["P_hash"]["upper"]="1"
        if cost.evaluate(capped,9)["failure_tickets_upper"]!=9:
            raise ValueError("whole population cap failed")
        missing=deepcopy(source)
        missing["primitive_upper"]["P_encctxt"]["basis"]=""
        unsupported=reject(lambda:cost.risk_upper(missing),"supply the value and scope")
        mismatch=deepcopy(source)
        mismatch["domain"]["query"]=next(q for q in c.QUERIES if q!=key)
        swapped=reject(lambda:cost.risk_upper(mismatch),"different query domain")
        results[key]={"synthetic_bound":"2/17","weights":[1,8,9,17,34,35],"ticket_caps":observed,
                      "unjustified_input":unsupported,"mismatched_query":swapped}
    return results


def verify(work,v,boundary_count=None):
    for path,digest in PARENTS.items():
        if sha(ROOT/path)!=digest:
            raise ValueError("changed evidence: "+path)
    parent=json.loads((ROOT/"proof/ideal-attestation/packet_advantage_arithmetic_evidence.json").read_bytes())
    if parent["inputs_sha256"][str(MATH.relative_to(ROOT))]!=sha(MATH):
        raise ValueError("changed resource theorem")
    for name,digest in parent["tools_sha256"].items():
        if sha(v.parent/name)!=digest:
            raise ValueError("changed tool: "+name)
    saved=c.risk.resources.underlying()
    ledger,transcript,g=game(work,saved)
    rejects=controls(transcript,g,saved,ledger)
    solver={}
    for key,row in ledger["queries"].items():
        expr=row["bound"]
        solver[key]=solver_check(v.parent/"z3",expr)
        for mutation in ("drop_reciprocal","halve_collision"):
            rejects[key+"_"+mutation]=solver_check(v.parent/"z3",expr,mutation)["outcome"]
    inputs=[HERE/name for name in ("check.py","conclusion.py","conclusions.json","cost.py","polynomial.py","tickets.rs")]
    inputs.extend([MATH,PACKETS/"query_resources.py",PACKETS/"query_driver.rs",PACKETS/"prepare_dummy_game.py",
                   PACKETS/"packet_advantage_inputs.py",ROOT/"proof/noise/check.py",BOUNDARY,ROOT/"tee/boundary/src/receipt_channel_hybrid.rs",
                   ROOT/"tee/boundary/src/finite_oracle.rs"])
    return {"game_sha256":saved["game_sha256"],"library_sha256":saved["library_sha256"],
            "cryptoverif_sha256":saved["tool_sha256"],"independent_matching_game_replays":2,
            "conclusions_sha256":cost.PIN,"expression_sha256":c.DIGESTS,
            "polynomial_identities":solver,"controls":rejects,"finite_arithmetic":arithmetic(work,v,boundary_count),
            "synthetic_regressions":examples(),"parents_sha256":PARENTS,"tools_sha256":parent["tools_sha256"],
            "inputs_sha256":{str(p.relative_to(ROOT)):sha(p) for p in inputs}}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus",type=Path,default=os.getenv("ZDR_VERUS"))
    args=parser.parse_args()
    if not args.verus:
        parser.error("source scripts/env.sh or give --verus")
    with tempfile.TemporaryDirectory(prefix="packet-auth-cost-") as tmp:
        result=verify(Path(tmp),args.verus.resolve())
    print(c.render(result),end="")
