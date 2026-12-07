from pathlib import Path
import runpy
import shutil

HERE=Path(__file__).resolve().parent
BASE=HERE.parent/"padded-reached-feedback/stage.py"


def stage(work,native):
    lib,paths=runpy.run_path(str(BASE))["stage"](work,native)
    src=HERE/"sensitive.rs"
    shutil.copyfile(src,lib.with_name("sensitive.rs"))
    with lib.with_name("hybrid.rs").open("a") as out:
        out.write('\n#[path="sensitive.rs"] pub mod sensitive;\n')
    return lib,[*paths,BASE,HERE/"stage.py",src]
