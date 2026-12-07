from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
BASE = PROOF / "padded-online-registry-reads/stage.py"
PENDING = PROOF / "padded-outstanding-read/pending.rs"


def stage(work, native):
    lib, inputs = runpy.run_path(str(BASE))["stage"](work, native)
    for p in [PENDING, HERE / "terminal.rs"]:
        shutil.copyfile(p, lib.with_name(p.name))
        with lib.open("a") as out:
            out.write(f"pub mod {p.stem};\n")
    return lib, [*inputs, BASE, PENDING, HERE / "terminal.rs", Path(__file__).resolve()]
