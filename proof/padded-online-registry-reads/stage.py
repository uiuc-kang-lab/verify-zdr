"""Stage original eager and registry sources with a ghost preservation fact on fragment()."""
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "padded-registry-reads/check.py"


def stage(work, native):
    lib, inputs = runpy.run_path(str(BASE))["stage"](work, native)
    registry = lib.parent / "flights/session/split/registry.rs"
    source = registry.read_text()
    anchor = "&&& after.handed()==before.handed()\n                &&& split::after"
    if source.count(anchor) != 1:
        raise ValueError("registry fragment contract changed")
    registry.write_text(source.replace(anchor, "&&& after.first()==before.first() && after.second()==before.second()\n                " + anchor))
    shutil.copyfile(HERE / "online.rs", lib.with_name("live_reads.rs"))
    with lib.open("a") as out:
        out.write("pub mod live_reads;\n")
    return lib, [*inputs, BASE, Path(__file__).resolve(), HERE / "online.rs"]
