"""Extend the common timed protocol with the existing roster and bounded retry laws."""
from pathlib import Path
import runpy
import shutil
import tempfile

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
TIMED = PROOF / "padded-wait-experiment/check.py"
MIXED = PROOF / "padded-mixed-roster"
RANK = PROOF / "padded-rank-joint-law/check.py"
RETRY = PROOF / "padded-retry-application/retry.rs"


def stage(work, native):
    lib, paths = runpy.run_path(str(TIMED))["stage"](work, native)
    rank = runpy.run_path(str(RANK))
    with tempfile.TemporaryDirectory(dir=work) as scratch:
        temp = Path(scratch)
        rank["stage"](temp)
        names = ["sampler", "wide", "linux", "rank", "factor", "joint_law"]
        for name in names:
            shutil.copyfile(temp / (name+".rs"), lib.with_name(name+".rs"))
    src = RETRY.read_text()
    body = src[src.index("pub type Words="):src.index("pub open spec fn ballot<")]
    combine=src[src.index("proof fn combine("):src.index("pub proof fn application<")].replace("proof fn combine(", "pub proof fn combine(")
    caps=PROOF/"padded-roster-advantage/application.rs"
    text=caps.read_text()
    numeric=text[text.index("proof fn substitute("):text.index("pub proof fn application<")].replace("proof fn substitute(","pub proof fn substitute(")
    paths.append(caps)
    lib.with_name("stops.rs").write_text("use vstd::prelude::*;use roster::{probability::Population,product::rows,workers as w};use crate::{joint_law as l,traffic};verus!{\n"+body+combine+numeric+"\n}\n")
    originals = [MIXED/"mixed.rs",MIXED/"work.rs",MIXED/"price.rs",PROOF/"padded-roster-advantage/prices.rs",HERE/"actors.rs",HERE/"observer.rs"]
    shutil.copyfile(HERE/"application.rs",lib.with_name("mixed_application.rs"))
    paths.append(HERE/"application.rs")
    names.append("mixed_application")
    for path in originals:
        shutil.copyfile(path,lib.with_name(path.name))
    with lib.open("a") as out:
        out.write("pub use confined_boundary::{challenge_sampling,noise_encoding};\n")
        for name in [*names,"stops",*(p.stem for p in originals)]:
            out.write(f"pub mod {name};\n")
    return lib,[*paths,TIMED,RANK,*rank["SOURCES"],RANK.with_name("law.rs"),RETRY,*originals,HERE/"stage.py"]
