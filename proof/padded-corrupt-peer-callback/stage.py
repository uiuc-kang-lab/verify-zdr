"""Attach the enrolled ordinary initiator to the unchanged mixed application."""
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "padded-mixed-wait-application/stage.py"


def stage(work, native):
    lib, paths = runpy.run_path(str(PARENT))["stage"](work, native)
    shutil.copyfile(HERE / "peer.rs", lib.with_name("peer.rs"))
    with lib.open("a") as out:
        out.write("pub mod peer;\n")
    return lib, [*paths, HERE / "peer.rs", PARENT]
