"""Attach the enrolled response-ready roster to the unchanged mixed application."""
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "padded-corrupt-peer-callback/stage.py"


def stage(work, native):
    lib, paths = runpy.run_path(str(PARENT))["stage"](work, native)
    shutil.copyfile(HERE / "registration.rs", lib.with_name("registration.rs"))
    with lib.open("a") as out:
        out.write("pub mod registration;\n")
    return lib, [*paths, HERE / "registration.rs", PARENT]
