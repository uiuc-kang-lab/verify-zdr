"""Attach the observer to the rich driver and replay the native poll observations."""
from pathlib import Path
import hashlib
import json
import runpy
import shutil

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "padded-interleaved-application/check.py"


def captured():
    receipt = HERE / "rebuilt-machine-evidence.json"
    report = json.loads(receipt.read_bytes())
    for name, pin in report["inputs_sha256"].items():
        if hashlib.sha256((HERE.parents[1] / name).read_bytes()).hexdigest() != pin:
            raise ValueError("linked replay input changed: " + name)
    body = ["use vstd::prelude::*;use crate::poll::*;verus! {"]
    for mode in ("checked", "direct"):
        rows = report["cases"][mode]
        body.append(f"pub fn {mode}(w:Worker)->(out:Worker) requires w.serial()==0, ensures out.route()==w.route() && out.serial()=={len(rows)}, {{")
        for ordinal, row in enumerate(rows):
            if row["ordinal"] != ordinal:
                raise ValueError("poll capture ordinal")
            rc = {"zero": 0, "ready": 1}[row["class"]]
            mask = row["revents_mask"]
            cancel = "true" if row["cancel"] else "false"
            cls = "Code::Ready" if rc else "Code::Zero"
            dec = "Code::Cancel" if row["cancel"] else "Code::Continue"
            body.extend([
                "let (p,_entry)=enter(w);",
                f"let(w,bit,notice)=returned(p,{rc},{mask});",
                f"assert((({mask}i16 & 0x2038i16)!=0i16) == {cancel}) by(bit_vector);",
                f"assert(bit=={cancel});",
                f"assert(w.mode()==Mode::Class ==> notice.unwrap().fields()==(w.route().0,{ordinal}u64,{cls}));",
                f"assert(w.mode()==Mode::Decision ==> notice.unwrap().fields()==(w.route().0,{ordinal}u64,{dec}));",
                "assert(w.mode()==Mode::Hidden ==> notice.is_none());"])
        body.append("w}")
    body.append("}")
    return "\n".join(body), receipt


def stage(work, native):
    lib, paths = runpy.run_path(str(PARENT))["stage"](work, native)
    shutil.copyfile(HERE / "poll.rs", lib.with_name("poll.rs"))
    body, receipt = captured()
    lib.with_name("poll_capture.rs").write_text(body)
    with lib.open("a") as out:
        out.write("pub mod poll; pub mod poll_capture;\n")
    return lib, [*paths, HERE / "poll.rs", PARENT, receipt]
