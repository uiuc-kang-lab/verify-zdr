#!/usr/bin/env python3
"""Verify the retained service's issued offer, two Noise flights and split keys."""
import hashlib
import json
import os
from pathlib import Path
import re
import tempfile

from check_retained_wire import PORT, ROOT, base, command, erased_functions, expanded_body, normalized_body, source_tree
from stage_issued_keys import HERE, PARENT, once, stage

CONTROLS = {
    "wrong_receive_split": ("noise_nk","noise_nk",None,
                            "&&& c.receive_key()==hkdf_first::<P>(ck2", "&&& c.receive_key()==hkdf_second::<P>(ck2"),
    "drop_origin_at_handoff": ("noise_nk","noise_nk",None,
                               "Stage::Established(c) => if Self::unused_transport(c) && c.session()",
                               "Stage::Established(c) => if c.session()"),
    "wrong_challenge_offset": ("effects",PORT,"identify_issued_record",
                               "let challenge=input.skip(4).take(32);","let challenge=input.skip(5).take(32);"),
    "wrong_document_offset": ("effects",PORT,"identify_issued_record","let doc=ofr.skip(176);","let doc=ofr.skip(175);"),
}


def erasure(staged, rustc, tools):
    args = [rustc,"--crate-name","confined_boundary","--crate-type","lib","--edition=2021",
            "-L",f"dependency={tools}","--extern",f"vstd={tools}/libvstd.rlib","-Zunpretty=expanded"]
    stock, candidate = [command([*args,src/"lib.rs"],staged,os.environ | {"RUSTC_BOOTSTRAP":"1"})
                        for src in (base.BOUNDARY,staged/"src")]
    modules = {}
    for mod in ("noise_nk","handshake","server"):
        bodies = [normalized_body(expanded_body(s,"pub mod "+mod+" {")) for s in (stock,candidate)]
        if bodies[0] != bodies[1]:
            raise ValueError("different erased module "+mod)
        modules[mod] = hashlib.sha256(bodies[0].encode()).hexdigest()
    return modules


def controls(work,flags):
    verdicts = {}
    for name,(module,scope,function,old,new) in CONTROLS.items():
        source = work/f"src/{module}.rs"
        original = source.read_text()
        selection = ["--verify-only-module",scope]
        if function:
            selection += ["--verify-function",function]
        try:
            source.write_text(once(original,old,new))
            status,log = base.checked([*flags,*selection,work/"src/lib.rs"],work)
        finally:
            source.write_text(original)
        error = re.search(r"^error: (assertion failed|postcondition not satisfied)",log,re.M)
        if (not status or not error or not re.search(rf"src/{module}\.rs:\d+:\d+",log)
                or not re.search(r"verification results:: \d+ verified, [1-9]\d* errors?",log)
                or re.search(r"error\[E|timed? ?out|rlimit|resource limit|internal error",log,re.I)):
            raise ValueError(f"missing semantic rejection for {name}\n{log[-1800:]}")
        verdicts[name] = error[1]
    return verdicts


def replay(work):
    verus = Path(os.environ["ZDR_VERUS"]).resolve()
    rustc = Path(command(["rustup","which","rustc"],work).strip())
    prior = json.loads(PARENT.read_bytes())
    if (base.sha(rustc) != prior["rustc_sha256"]
            or any(base.sha(verus.parent/name) != h for name,h in prior["tools_sha256"].items())
            or any(source_tree(ROOT/name) != h for name,h in prior["source_trees_sha256"].items())):
        raise ValueError("different selected toolchain or production source")
    stage(work)
    tree = source_tree(work/"src")
    flags = [verus,"--crate-name","confined_boundary","--crate-type","lib","--triggers-mode","silent",
             "--rlimit","60","--num-threads","4"]
    count = base.strict([*flags,"--no-cheating",work/"src/lib.rs"],work)
    erased = erased_functions(work,rustc,verus.parent)
    if erased != prior["erased_service_bodies_sha256"]:
        raise ValueError("different erased service paths")
    modules = erasure(work,rustc,verus.parent)
    rejected = controls(work,flags)
    if source_tree(work/"src") != tree:
        raise ValueError("changed positive proof after controls")
    sources = [PARENT,Path(__file__),HERE/"stage_issued_keys.py",HERE/"issued_split.rs.in",HERE/"issued_record.rs.in",
               ROOT/"tee/src/channel.rs",ROOT/"tee/src/noise.rs"]
    return {"strict_verified":count,"staged_boundary_sha256":tree,"source_trees_sha256":prior["source_trees_sha256"],
            "tools_sha256":prior["tools_sha256"],"rustc_sha256":prior["rustc_sha256"],"semantic_controls":rejected,
            "erased_module_sha256":modules,"erased_service_bodies_sha256":erased,
            "source_sha256":{str(p.relative_to(ROOT)):base.sha(p) for p in sources}}


if __name__ == "__main__":
    with tempfile.TemporaryDirectory() as tmp:
        print(json.dumps(replay(Path(tmp)),indent=2,sort_keys=True))
