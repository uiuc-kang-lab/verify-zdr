"""Stage the original physical session and ordered multiplexed relay together."""
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
PARENT = HERE.parent / "padded-physical-publication/stage.py"
RELAY = HERE.parent / "multiplexed-session-relay/relay.rs"


def stage(work):
    lib, paths = runpy.run_path(str(PARENT))["stage"](work)
    shutil.copyfile(RELAY, lib.with_name("relay.rs"))
    with lib.open("a") as output:
        output.write("pub use confined_boundary::effects;pub mod relay;\n")
    physical = lib.parent / "flights/session/physical.rs"
    shutil.copyfile(HERE/"overlap.rs", physical.with_name("overlap.rs"))
    with physical.open("a") as output:
        output.write('\n#[path="overlap.rs"] pub mod overlap;\n')
    with lib.with_name("activation.rs").open("a") as output:
        output.write("verus! {impl Buffer {pub(crate) fn physical_offset(&self)->(n:usize) ensures n==self.offset() {self.offset}}}\n")
    return lib,[*paths,PARENT,RELAY,HERE/"stage.py",HERE/"overlap.rs"]
