"""Stage the continuation session, its typed prefix port and the native cut adapter."""
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
PARENT = PROOF / "padded-continuation-port/check.py"


def stage(work):
    lib, paths = runpy.run_path(str(PARENT))["stage"](work)
    split = lib.parent/"flights/session/split.rs"
    with split.open("a") as target:
        target.write('\n#[path="physical.rs"] pub mod physical;\n')
    shutil.copyfile(HERE/"physical.rs", split.with_name("physical.rs"))
    with lib.with_name("activation.rs").open("a") as target:
        target.write("""
verus! {
impl Buffer {
    pub(crate) fn physical_frame(&self)->(out:(usize,u8,&[u8]))
        ensures out.0==self.owner(),out.1==self.phase(),out.2@==self.wire(),
    {(self.owner,self.phase,self.wire.as_slice())}
}
}
""")
    lib.with_name("counted_write.rs").write_text(lowered_write())
    with lib.open("a") as target:
        target.write("pub mod counted_write;\n")
    return lib,[*paths,PARENT,HERE/"physical.rs",HERE/"stage.py",PROOF.parent/"tee/boundary/src/stream.rs"]


def lowered_write():
    # Keep exactly the original native stream loop; expose its existing local
    # offset at each return so the caller can retain a failed write's prefix.
    source = PROOF.parent / "tee/boundary/src/stream.rs"
    original = source.read_text()
    start = original.index("pub fn write_all<S: Raw>")
    body = original[original.index("{\n    let ghost initial",start):original.index("\npub struct Checked",start)]
    if body.count("return false;") != 2 or body.count("    true\n}") != 1:
        raise ValueError("changed native writer return sites")
    body = body.replace("return false;","return (false,offset);").replace("    true\n}","    (true,offset)\n}")
    return """
use vstd::prelude::*;
use confined_boundary::stream::{Raw,Step};
verus! {
#[verifier::exec_allows_no_decreases_clause]
pub fn write_counted<S:Raw>(stream:&mut S,bytes:&[u8])->(out:(bool,usize))
    ensures final(stream).received()==old(stream).received(),
        out.1<=bytes.len() && (out.0==(out.1==bytes.len())),
        final(stream).observed()==old(stream).observed()+bytes@.take(out.1 as int),
""" + body + "\n}\n"
