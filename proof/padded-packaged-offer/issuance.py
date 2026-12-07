"""Check the signed report provenance theorem with the fixed-cap approval entry."""
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

import build

HERE = build.HERE


def stage(work):
    entry = build.stage(work)
    prior = json.loads((HERE/"evidence.json").read_bytes())
    sha = build.legacy.sha
    for name, digest in prior["staged_sha256"].items():
        if sha(entry.with_name(name)) != digest:
            raise ValueError("padded approval source changed: " + name)
    history = build.load("signing_history", HERE.parent/"offer-signing-history/check.py")
    inputs = dict(history.MODULES, padded_report_issuance=HERE/"issuance.rs")
    for name, path in inputs.items():
        shutil.copyfile(path, entry.with_name(name+".rs"))
        with entry.open("a") as f:
            f.write(f"\npub mod {name};\n")
    # The decoder already proves agreement on key spans and value ends for
    # every accepted derivation. Retain that fact in its erased postcondition.
    doc = entry.with_name("attestation_document.rs")
    source = doc.read_text()
    old = "(exists|first:int,es:Seq<Entry>| document(bytes@,first,es)) ==> result is Some,"
    pattern = "pub fn decode(bytes:&[u8])->(result:Option<Document>)"
    left, function = source.split(pattern)
    head, rest = function.split("pub fn parse(",1)
    if head.count(old)!=1:
        raise ValueError("changed document decoder")
    head = head.replace(old, old+"""
        forall|first:int,es:Seq<Entry>| #[trigger] document(bytes@,first,es)
            ==> match result {Some(d)=>same_entries(d.entries@,es),None=>false},""")
    observer = HERE/"module_id.rs"
    doc.write_text(left+pattern+head+"pub fn parse("+rest+'\n#[path="module_id.rs"] pub mod module_id;\n')
    shutil.copyfile(observer,entry.with_name("module_id.rs"))
    return entry, [*inputs.values(),observer,Path(__file__),HERE/"evidence.json"]


def check(work):
    entry, paths = stage(work)
    sha = build.legacy.sha
    exe = Path(os.environ["ZDR_VERUS"])
    tool_pins = json.loads((HERE.parent/"packaged-offer/evidence.json").read_bytes())["tools_sha256"]
    for name, pin in tool_pins.items():
        if sha(exe.parent/name) != pin:
            raise ValueError("changed proof tool: "+name)
    args = [exe,"--crate-type","lib","--num-threads","4","--rlimit","60","--triggers-mode","silent"]
    def run(extra):
        return subprocess.run([*args,*extra,entry],cwd=work,stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT,text=True,timeout=1200)
    good = run(["--no-cheating"])
    result = re.search(r"^verification results:: (\d+) verified, 0 errors",good.stdout,re.M)
    if good.returncode or not result:
        raise ValueError(good.stdout[-4000:])
    article = entry.with_name("padded_report_issuance.rs")
    source = article.read_text()
    controls = {"different signed payload":("e.payload@==approved.payload@", "e.payload@!=approved.payload@"),
                "exclude another signing oracle":("Input::Other(m)=>m==signed::message(approved.protected@,approved.payload@)",
                                                    "Input::Other(_)=>false")}
    for label,(old,new) in controls.items():
        if source.count(old)!=1:
            raise ValueError(old)
        article.write_text(source.replace(old,new))
        bad = run(["--verify-only-module","padded_report_issuance","--verify-function","*recorded_report"])
        if bad.returncode!=1 or not re.search(r"^error: (assertion failed|postcondition not satisfied)",bad.stdout,re.M):
            raise ValueError(label+"\n"+bad.stdout[-3000:])
    return dict(verified=int(result[1]), tools_sha256=tool_pins, rejected=list(controls),
                sha256={str(p.relative_to(build.ROOT)):sha(p) for p in paths})


if __name__=="__main__":
    with tempfile.TemporaryDirectory() as work:
        print(json.dumps(check(Path(work)),indent=2,sort_keys=True))
