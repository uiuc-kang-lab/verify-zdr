#!/usr/bin/env python3
"""Check the request theorem in the production inference, boundary and producer crates."""

import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

from check_decoder import HERE, ROOT

MODULES = (
    "chat_format_utf8", "input_utf8_induction", "chat_input_pipeline",
    "encode_driver_fold", "nfc_induction", "bpe_induction", "piece_fold", "encoder_result_fold",
    "decoder_composition", "decoder_sequence", "generation_replay",
    "text_decode_folds", "greedy_text", "application_text",
)
CONTROLS = (
    ("request_id_shift", "seq![2u8]+packet.subrange(1,9)", "seq![2u8]+packet.subrange(2,10)"),
    ("drop_first_user_byte", "&&& a::captured(model,packet.skip(17),records::token_count", "&&& a::captured(model,packet.skip(18),records::token_count"),
    ("ignore_requested_budget", "&&& a::captured(model,packet.skip(17),records::token_count(request) as usize,t,bytes", "&&& a::captured(model,packet.skip(17),1usize,t,bytes"),
    ("emit_unrendered_byte", "seq![status]+body", "seq![status]+body+seq![1u8]"),
    ("publish_error_as_success", "Completion::Rejected=>1u8, Completion::Cancelled=>2u8,_=>3u8",
     "Completion::Rejected=>0u8, Completion::Cancelled=>2u8,_=>3u8"),
)


def verified(command, env, cwd, modules=(), failure=False):
    result = subprocess.run(command, env=env, cwd=cwd, text=True, capture_output=True, timeout=5400)
    log = result.stdout + result.stderr
    totals = re.search(r"verification results:: (\d+) verified, (\d+) errors?", log)
    if failure:
        if (result.returncode == 0 or not totals or not int(totals[2])
                or not re.search(r"(postcondition not satisfied|precondition not satisfied|assertion failed)", log)
                or not re.search(r"application_record\.rs:\d+:\d+", log)
                or re.search(r"timed out|resource limit|rlimit|internal error", log, re.I)):
            raise ValueError("control did not produce a semantic failure in the theorem\n" + log)
    elif (result.returncode or not totals or int(totals[2]) or not int(totals[1])
            or not modules and "partial verification" in log):
        raise ValueError("strict verification failed\n" + log)
    return dict(verified=int(totals[1]), errors=int(totals[2]))


def run(verus, controls):
    env = os.environ | {"RUST_MIN_STACK": "67108864", "ZDR_VERUS": str(verus)}
    with tempfile.TemporaryDirectory() as temp:
        work = Path(temp)
        src, producer, exports = (work / n for n in ("src", "producer", "exports"))
        shutil.copytree(ROOT / "src", src)
        shutil.copytree(ROOT / "models/tokenizer", work / "models/tokenizer")
        shutil.copytree(ROOT / "tee/producer/src", producer)
        for name in MODULES:
            file = name + ".rs"
            code = (HERE / file).read_text()
            if name == "chat_format_utf8":
                code = "pub use crate::tokenizer::verified_format::format_bytes;\n" + code
            (src / file).write_text(code)
        with (src / "lib.rs").open("a") as f:
            f.write("\n#[cfg(verus_keep_ghost)] mod production {"
                    "pub use crate::tokenizer::verified_decode::{width,continuation}; }\n")
            for name in MODULES:
                f.write(f"#[cfg(verus_keep_ghost)] pub mod {name};\n")
        target = producer / "application_record.rs"
        shutil.copy2(HERE / target.name, target)
        with (producer / "lib.rs").open("a") as f:
            f.write("\n#[cfg(verus_keep_ghost)] pub mod application_record;\n")
        subprocess.run(["bash", ROOT / "scripts/verify-stdlib.sh", exports], check=True,
                       env=env, cwd=work, stdout=subprocess.DEVNULL)
        base = [str(verus), "--crate-type", "lib", "--num-threads", "1", "--triggers-mode", "silent"]
        std = ["--import", f"tokenizer_std_specs={exports}/std.vir",
               "--extern", f"tokenizer_std_specs={exports}/libtokenizer_std_specs.rlib",
               "-L", f"dependency={exports}"]
        result = {}
        for name, lib, imports in (
            ("confined_inference", src / "lib.rs", [*std, "--cfg", 'feature="decoder"', "--cfg", 'feature="tokenizer"']),
            ("confined_boundary", ROOT / "tee/boundary/src/lib.rs", []),
        ):
            cmd = [*base, "--crate-name", name, "--no-cheating", *imports,
                   "--export", str(exports / (name + ".vir")), "--compile", "--out-dir", exports, lib]
            result[name] = verified(cmd, env, work)
        prod = [*base, "--crate-name", "confined_producer", *std]
        for name in ("confined_inference", "confined_boundary"):
            prod += ["--import", f"{name}={exports}/{name}.vir", "--extern", f"{name}={exports}/lib{name}.rlib"]
        lib = producer / "lib.rs"
        result["confined_producer"] = verified([*prod, "--no-cheating", lib], env, work)
        checked = {}
        if controls:
            original = target.read_text()
            for name, old, new in CONTROLS:
                if original.count(old) != 1:
                    raise ValueError("mutation selector drifted: " + name)
                target.write_text(original.replace(old, new))
                checked[name] = verified([*prod, "--verify-module", "application_record", lib],
                                         env, work, modules=("application_record",), failure=True)
        return {"strict": result, "rejected_controls": checked}


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--verus", type=Path, default=ROOT / ".tools/verus/verus-x86-linux/verus")
    parser.add_argument("--controls", action="store_true")
    args = parser.parse_args()
    print(json.dumps(run(args.verus.resolve(), args.controls), indent=2))
