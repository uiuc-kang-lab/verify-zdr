"""Verify the inherited signed 45-term arithmetic and the conditional substitution."""
from hashlib import sha256
from pathlib import Path
import re
import shutil
import subprocess
import sys
import pricing as p

HERE = Path(__file__).resolve().parent
ARITHMETIC = "proof/ideal-attestation/packet_advantage_arithmetic_evidence.json"
EXPRESSION = "proof/noise-packets/packet_advantage_bound_evidence.json"
PINS = {ARITHMETIC:"db1d975d780997f78558231c8d32776fcdbff01c2ff604504f52aa01df8fa9a4",
        EXPRESSION:"6b051f9173000e6a8e2baba35617d8eac1ab6ab0c89763d7741ddf399695b981"}
CONTROL = {
    "discard_unpriced_advantage":("else {r.advantage}","else {0}"),
    "omit_ideal_addend_when_priced":("clip(r.ideal+r.certified.unwrap_or(0),den)",
                                      "clip(r.certified.unwrap_or(0),den)"),
    "omit_reverse_first_refusal":("reported(q,missing(rows))+left+right,den)",
                                  "reported(q,missing(rows))+left,den)"),
}

def sha(path):
    return sha256(path.read_bytes()).hexdigest()

def stage(root, where):
    originals = {}
    for path, pin in PINS.items():
        p.need(sha(root/path)==pin,"changed original arithmetic evidence")
        originals[path] = p.load_json(root/path)
    proof = root/"proof/noise-packets"
    for name in ("packet_advantage_instance.py","packet_advantage_inputs.py","query_resources.py"):
        path = "proof/noise-packets/"+name
        p.need(sha(root/path)==originals[EXPRESSION]["inputs_sha256"][path],"different original generator")
    sys.path.insert(0,str(proof))
    import packet_advantage_instance as generated
    import packet_advantage_inputs as inputs
    expression = generated.generate(inputs.resources.underlying())
    p.need(sha256(expression.encode()).hexdigest()==originals[EXPRESSION]["generated_statement_sha256"],
           "signed theorem differs")
    arithmetic = "proof/ideal-attestation/packet_advantage_arithmetic.rs"
    p.need(sha(root/arithmetic)==originals[ARITHMETIC]["inputs_sha256"][arithmetic],
           "different original sum definition")
    prefix = (root/arithmetic).read_text().split("// An arbitrary list of positive-denominator risk bounds",1)[0]
    expr = expression.split("pub proof fn bound(f:Assignment",1)[0]
    assert expr!=expression and "pub proof fn selected(" in expr
    # The selected monomial decomposition is independent of the later game guessing theorem.
    unused = "use confined_boundary::receipt_channel_hybrid::guess;\n"
    source = prefix.replace(unused,"")+"}\n}\n"+expr.replace(unused,"")+"}\n}\n"
    (where/"base.rs").write_text(source)
    return sha256(source.encode()).hexdigest(), originals[EXPRESSION]["tools_sha256"]

def run(cmd,w,mutant=None):
    out=subprocess.run([str(x) for x in cmd],cwd=w,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if mutant is not None:
        p.need(out.returncode!=0 and "postcondition not satisfied" in out.stdout and
               re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",out.stdout)
               and "limit (rlimit) exceeded" not in out.stdout,"invalid semantic control "+mutant+"\n"+out.stdout)
        return
    ok=re.search(r"verification results:: (\d+) verified, 0 errors",out.stdout)
    p.need(out.returncode==0 and ok,"positive strict proof failed\n"+out.stdout)
    return int(ok[1])

def verify(root,w,v):
    staged,tools = stage(root,w)
    p.need(tools=={n:sha(v.parent/n) for n in tools},"different verifier tools")
    flags=[v,"--no-cheating","--num-threads","1","--triggers-mode","silent","--rlimit","25","--crate-type","lib"]
    base=run(flags+["--compile","--crate-name","certificate_base","--export",w/"base.vir","base.rs"],w)
    src=w/"substitution.rs"
    source=(HERE/src.name).read_text(); src.write_text(source)
    joined=flags+["--extern","certificate_base="+str(w/"libcertificate_base.rlib"),
                  "--import","certificate_base="+str(w/"base.vir"),src.name]
    count=run(joined,w)
    for name,(old,new) in CONTROL.items():
        p.need(source.count(old)==1,"ambiguous mutation "+name)
        src.write_text(source.replace(old,new))
        run(joined,w,name)
    return {"signed_source_sha256":staged,"signed_obligations":base,"joined_obligations":count,
            "mutations":sorted(CONTROL),"tools_sha256":tools}
