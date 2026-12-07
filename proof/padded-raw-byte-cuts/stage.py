from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
BASE = HERE.parent/"padded-raw-application/stage.py"


def stage(work,native):
    lib,paths=runpy.run_path(str(BASE))["stage"](work,native)
    path=HERE/"projection.rs"
    shutil.copyfile(path,lib.with_name("byte_cuts.rs"))
    with lib.open("a") as sink:
        sink.write("pub mod byte_cuts;\n")
    return lib,[*paths,BASE,HERE/"stage.py",path]
