"""Place the exact packet query interpretation beside the real endpoint theorem."""
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
ACTIVE = HERE.parent / "active-record-exchange"
ORIGIN = HERE.parent / "packet-authentication-origin"
COST = HERE.parent / "packet-authentication-cost"


def stage(work):
    lib = runpy.run_path(str(ACTIVE / "stage.py"))["stage"](work)
    additions = {"packet_events": ORIGIN / "events.rs", "application_authentication": HERE / "events.rs",
                 "application_authentication_bound": HERE / "bound.rs"}
    for module, path in additions.items():
        target = lib.with_name(module + ".rs")
        if target.exists():
            raise ValueError("duplicate proof module " + module)
        shutil.copyfile(path, target)
        with lib.open("a") as out:
            out.write("\n#[cfg(verus_keep_ghost)] pub mod " + module + ";\n")
    math = HERE.parent / "ideal-attestation/packet_advantage_arithmetic.rs"
    shutil.copyfile(math, lib.with_name("cv_math.rs"))
    shutil.copyfile(COST / "tickets.rs", lib.with_name("cv_tickets.rs"))
    terms = runpy.run_path(str(HERE / "terms.py"))["generate"]()
    lib.with_name("application_query_terms.rs").write_text(terms)
    with lib.open("a") as out:
        out.write("\n#[cfg(verus_keep_ghost)] extern crate self as confined_boundary;\n")
        for module in ("cv_math", "cv_tickets", "application_query_terms"):
            out.write("#[cfg(verus_keep_ghost)] pub mod " + module + ";\n")
        out.write("#[cfg(verus_keep_ghost)] pub use cv_math::packet_math;\n")
    return lib
