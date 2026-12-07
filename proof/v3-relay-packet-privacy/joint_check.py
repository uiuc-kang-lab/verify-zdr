"""Check the typed reduction inside the staged V3 application proof."""
import importlib.util
from pathlib import Path
import subprocess
import tempfile

HERE = Path(__file__).resolve().parent
MODULE = "retirement_calendar::raw::host::wire::packet_join"


def check(lib, flags, exports):
    handshake = HERE.parent / "v3-attested-key-law"
    spec = importlib.util.spec_from_file_location("v3_attested_stage", handshake / "check.py")
    attested = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(attested)
    with tempfile.TemporaryDirectory() as directory:
        work = Path(directory)
        build, deps = attested.stage(exports, work)
        packet_flags = [*deps, "--crate-name", "v3_packet", "--export", "packet.vir", "--compile", "src/lib.rs"]
        print(build.verify(work, packet_flags), flush=True)
        extra = ["-L", f"dependency={work}", "--extern", f"privacy_base={work}/libprivacy_base.rlib",
                 "--import", f"privacy_base={work}/base.vir", "--extern", f"v3_packet={work}/libv3_packet.rlib",
                 "--import", f"v3_packet={work}/packet.vir"]
        parent = lib.parent / "wire_host_retirement.rs"
        original = parent.read_text()
        article = lib.parent / "packet_join.rs"
        sampler = lib.parent / "joint_sampling.rs"
        sampler.write_text((HERE / "joint_sampling.rs").read_text())
        codec = lib.parent / "joint_codec.rs"
        codec.write_text((HERE / "joint_codec.rs").read_text())
        retirement = lib.parent / "attested_retirement.rs"
        overlap = lib.parent / "attested_overlap.rs"
        overlap_proof = (handshake / "overlap.rs").read_text()
        overlap.write_text(overlap_proof)
        retirement.write_text((handshake / "retirement.rs").read_text() + '\n#[path="attested_overlap.rs"] pub mod overlap;\n')
        proof = (HERE / "joint.rs").read_text() + '\n#[path="attested_retirement.rs"] pub mod attested;\n'
        try:
            parent.write_text(original + '\n#[path="packet_join.rs"] pub mod packet_join;\n')
            article.write_text(proof)
            subprocess.run([*flags, *extra, "--rlimit", "40", "--no-cheating", lib], cwd=lib.parent, check=True)
            controls = [
                ("(n*tally(o,r).2+m*tally(o,s).2)", "(m*tally(o,s).2)"),
                ("codec_loss(o,s,k)+nested::lost", "0nat+nested::lost"),
            ]
            filter_line = "let admitted=gate::select(z,checked(o,s,p,w));"
            if overlap_proof.count(filter_line) != 1:
                raise ValueError(filter_line)
            overlap.write_text(overlap_proof.replace(filter_line,"let admitted=z;"))
            rejected = subprocess.run([*flags, *extra, "--verify-only-module", MODULE+"::attested::overlap",
                                       "--verify-function","certify_joint","--rlimit","40",lib],
                                      cwd=lib.parent,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if rejected.returncode != 1 or not any(reason in rejected.stdout for reason in
                    ("postcondition not satisfied","assertion failed","precondition not satisfied")):
                raise RuntimeError(rejected.stdout)
            print("rejected credit on an uncertified physical path",flush=True)
            overlap.write_text(overlap_proof)
            attested_proof = retirement.read_text()
            before = "+den*(n*x.2+m*y.2)"
            if attested_proof.count(before) != 1:
                raise ValueError(before)
            retirement.write_text(attested_proof.replace(before, "+den*(n*x.2)"))
            failure = subprocess.run([*flags, *extra, "--verify-only-module", MODULE + "::attested",
                                      "--verify-function", "comparison", "--rlimit", "40", lib],
                                     cwd=lib.parent,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
            if failure.returncode != 1 or "postcondition not satisfied" not in failure.stdout:
                raise RuntimeError(failure.stdout)
            print("rejected removal of ideal retirement failures",flush=True)
            retirement.write_text(attested_proof)
            for before, after in controls:
                if proof.count(before) != 1:
                    raise ValueError(before)
                article.write_text(proof.replace(before, after))
                result = subprocess.run([*flags, *extra, "--verify-only-module", MODULE, "--verify-function",
                                         "comparison", "--rlimit", "40", lib], cwd=lib.parent,
                                        text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if result.returncode != 1 or "postcondition not satisfied" not in result.stdout:
                    raise RuntimeError(result.stdout)
                print(f"rejected joint proof change: {before}", flush=True)
        finally:
            parent.write_text(original)
            article.unlink(missing_ok=True)
            sampler.unlink(missing_ok=True)
            codec.unlink(missing_ok=True)
            retirement.unlink(missing_ok=True)
            overlap.unlink(missing_ok=True)
