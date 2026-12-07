"""Attach a proof over the owned first-record calls to their unchanged source."""
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "interrupted-client-exchange"


def extend(lib):
    if not lib.with_name("interrupted_client_exchange.rs").is_file():
        raise ValueError("stage the monitored client and returning service first")
    if lib.with_name("active_record_exchange.rs").exists():
        raise ValueError("duplicate active record module")
    with lib.with_name("source_transport_handoff.rs").open("a") as writer:
        writer.write("\n" + (HERE / "pair.rs").read_text())
    shutil.copyfile(HERE / "exchange.rs", lib.with_name("active_record_exchange.rs"))
    with lib.open("a") as writer:
        writer.write("\n#[cfg(verus_keep_ghost)] pub mod active_record_exchange;\n")
    return lib


def stage(work):
    return extend(runpy.run_path(str(PARENT / "stage.py"))["stage"](work))
