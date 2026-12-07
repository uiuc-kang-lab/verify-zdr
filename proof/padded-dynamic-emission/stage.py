from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "padded-dynamic-retry/stage.py"


def stage(work, native):
    lib, inputs = runpy.run_path(str(BASE))["stage"](work, native)
    source = HERE / "dispatch.rs"
    shutil.copyfile(source, lib.with_name("dynamic_emission.rs"))
    with lib.open("a") as out:
        out.write("pub mod dynamic_emission;\n")
    return lib, [*inputs, BASE, source, HERE / "stage.py"]
