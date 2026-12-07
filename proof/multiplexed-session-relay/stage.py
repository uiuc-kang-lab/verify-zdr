"""Register the executable relay and bind its prefix predicate to the application."""
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]


def extend(lib):
    target = lib.with_name("multiplexed_session_relay.rs")
    if target.exists():
        raise ValueError("relay already present in stage")
    shutil.copyfile(HERE / "relay.rs", target)
    with lib.open("a") as output:
        output.write("\npub mod multiplexed_session_relay;\n")
    return lib


def stage(work):
    source = (ROOT / "tee/boundary/src/effects.rs").read_text()
    start = source.index("pub open spec fn prefix(")
    end = source.index("\n}", start) + 2
    (work / "effects.rs").write_text("use vstd::prelude::*;\nverus! {\n" + source[start:end] + "\n}\n")
    lib = work / "lib.rs"
    lib.write_text("#![no_std]\nextern crate alloc;\npub mod effects;\n")
    return extend(lib)
