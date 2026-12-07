"""Extend the interrupted application proof with the verified FIFO relay."""

from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
EXCHANGE = HERE.parent / "interrupted-client-exchange"
RELAY = HERE.parent / "multiplexed-session-relay"
ARTICLES = {"reach": "reach.rs", "occurrence": "occurrence.rs", "relayed_handler_output": "sessions.rs"}


def extend(lib):
    runpy.run_path(str(RELAY / "stage.py"))["extend"](lib)
    for name, source in ARTICLES.items():
        target = lib.with_name(name + ".rs")
        if target.exists():
            raise ValueError("existing module " + name)
        shutil.copyfile(HERE / source, target)
        with lib.open("a") as output:
            output.write("\n#[cfg(verus_keep_ghost)] pub mod " + name + ";\n")
    return lib


def stage(work):
    return extend(runpy.run_path(str(EXCHANGE / "stage.py"))["stage"](work))
