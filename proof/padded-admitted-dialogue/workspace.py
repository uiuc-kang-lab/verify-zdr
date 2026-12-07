"""Verify fixed dialogue capacities and cleanup on the selected producer's executable bodies."""
import argparse
import os
import re
from pathlib import Path
import subprocess
import tempfile

ROOT=Path(__file__).resolve().parents[2]

def once(source, before, after):
    if source.count(before)!=1:
        raise ValueError("ambiguous producer contract: "+before)
    return source.replace(before,after)

def check(exports):
    with tempfile.TemporaryDirectory() as tmp:
        work=Path(tmp)
        source=(ROOT/"tee/producer/src/lib.rs").read_text()
        # The Nitro workspace is zero-initialized at this public shape before
        # admission. Specialize only ghost contracts; keep the production bodies.
        shape="""pub open spec fn dialogue_shape(s:text::Shape)->bool {
            s.template==32768 && s.normalized==131072 && s.scratch==131072
            && s.prompt==2048 && s.generated==256 && s.logits==151936
        }"""
        source=once(source,"pub open spec fn limits()",shape+"\npub open spec fn limits()")
        source=once(source,"requires confined_inference::native_float::native_model(),forall",
                    "requires buffers.clean(),dialogue_shape(buffers.shape()),confined_inference::native_float::native_model(),forall")
        source=once(source,"self.decoder.limit()==CONTEXT && forall",
                    "self.buffers.clean() && self.decoder.position()==0 && dialogue_shape(self.buffers.shape()) && self.decoder.limit()==CONTEXT && forall")
        (work/"lib.rs").write_text(source)
        for module in (ROOT/"tee/producer/src").glob("*.rs"):
            if module.name != "lib.rs":
                (work/module.name).write_bytes(module.read_bytes())
        startup = work / "startup.rs"
        original = "requires confined_inference::native_float::native_model(), forall"
        body = startup.read_text()
        if body.count(original) != 2:
            raise ValueError("unexpected startup contracts")
        startup.write_text(body.replace(original,
            "requires buffers.clean(),crate::dialogue_shape(buffers.shape()),confined_inference::native_float::native_model(), forall"))
        args=[os.environ["ZDR_VERUS"],"--crate-name","confined_producer","--crate-type","lib",
              "--no-cheating","--compile","--triggers-mode","silent","-L",f"dependency={exports}"]
        for name in ("confined_inference","confined_boundary","tokenizer_std_specs"):
            args+=["--import",f"{name}={exports}/{name}.vir","--extern",f"{name}={exports}/lib{name}.rlib"]
        subprocess.run([*args,work/"lib.rs"],cwd=work,check=True)

def allocation(exports, zeroize):
    source = (ROOT / "tee/nitro/src/inference.rs").read_text()
    config = (ROOT / "tee/nitro/src/config.rs").read_text()
    constants = [re.search(r"pub const " + key + r": usize = [^;]+;", config)[0]
                 for key in ("CONTEXT", "MAX_NEW_TOKENS")]
    allocator = source[source.index("pub struct Workspace"):source.index("    pub fn producer")]
    with tempfile.TemporaryDirectory() as tmp:
        work = Path(tmp)
        fixture = work / "allocation.rs"
        fixture.write_text("use confined_inference::{qwen3,tokenizer}; use zeroize::Zeroizing;\n"
                           + "#[derive(Debug)] pub enum ServiceError {Failed}\n" + "\n".join(constants)
                           + "\n" + allocator + "}\n" + Path(__file__).with_name("allocation.rs").read_text())
        subprocess.run(["rustc", "--edition=2021", "-O", fixture, "-L", f"dependency={exports}",
                        "-L", "dependency=" + str(Path(os.environ["ZDR_VERUS"]).parent),
                        "--extern", f"confined_inference={exports}/libconfined_inference.rlib",
                        "--extern", f"zeroize={zeroize}", "-o", work / "allocation"], check=True)
        subprocess.run([work / "allocation"], check=True)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("exports",type=Path)
    p.add_argument("zeroize", type=Path, help="native rlib from the locked release build")
    args = p.parse_args()
    check(args.exports.resolve())
    allocation(args.exports.resolve(), args.zeroize.resolve())
