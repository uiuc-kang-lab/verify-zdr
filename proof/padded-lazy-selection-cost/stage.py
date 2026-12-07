from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "padded-lazy-dispatch-bank/stage.py"


def stage(work, native):
    lib, paths = runpy.run_path(str(BASE))["stage"](work, native)
    src = HERE / "selection.rs"
    shutil.copyfile(src, lib.with_name("selection_cost.rs"))
    with lib.open("a") as f:
        f.write("pub mod selection_cost;\n")
    return lib, [*paths, BASE, HERE/"stage.py",src]
