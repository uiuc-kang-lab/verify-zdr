"""Extend the canonical mixed application with its original byte-word selector."""
from pathlib import Path
import runpy
import shutil

HERE=Path(__file__).resolve().parent
PROOF=HERE.parent
PARENT=PROOF/"padded-mixed-wait-application/stage.py"
SELECT=PROOF/"padded-retry-selector/selector.rs"

def stage(work,native):
    lib,paths=runpy.run_path(str(PARENT))["stage"](work,native)
    stops=lib.with_name("stops.rs")
    text=stops.read_text()
    anchor="proof fn population(ws:"
    if text.count(anchor)!=1:
        raise ValueError("changed retry population theorem")
    stops.write_text(text.replace(anchor,"pub "+anchor))
    for name,src in (("selector",SELECT),("exhaustion",HERE/"exhaustion.rs"),("failed",HERE/"failed.rs"),("exhausted_application",HERE/"application.rs")):
        shutil.copyfile(src,lib.with_name(name+".rs"))
        with lib.open("a") as out:
            out.write(f"pub mod {name};\n")
        paths.append(src)
    return lib,[*paths,PARENT,HERE/"stage.py"]
