"""Attach scoped issuer-row types and challenge their address and lifetime checks."""
import json
from pathlib import Path
import subprocess
import tempfile

import check_joined_issuer as joined

ROWS = Path(__file__).with_name("scoped_issuer_rows.rs.in")
MODULE = "effects::measured_prelude::owned"
BOUNDARY = "confined_boundary"
FACTORY = """
// Rust assigns a fresh invariant lifetime to each lexical run.
#[cfg(not(verus_keep_ghost))]
pub fn with_source_rows<R>(body: impl for<'run> FnOnce(SourceFactory<'run>) -> R) -> R {
    body(SourceFactory { brand: core::marker::PhantomData })
}
"""
ROW_METHODS = ("SourceFactory::borrow_roster", "SourceLoan::allocate", "SourceQueued::context",
               "SourceWriting::write", "row_respond", "SourceSecond::write", "SourceLoan::certify",
               "allocated_until_certification")
# Each mutation removes one executable guard while keeping its contract.
CONTROLS = (
    ("accept_foreign_challenge", BOUNDARY, "SourceQueued::context",
     "if !crate::policy::same_bytes(&self.challenge,received){return None;}", "if false{return None;}"),
    ("respond_for_other_context", BOUNDARY, "row_respond",
     "if opened.ctx!=ctx{return None;}", "if false{return None;}"),
    ("certify_other_attempt", BOUNDARY, "SourceLoan::certify",
     " || v.worker.label.attempt!=label.attempt", ""),
    ("certify_nonmember", BOUNDARY, "SourceLoan::certify",
     "!self.roster.member(label.client) || label.attempt>=self.roster.next", "label.attempt>=self.roster.next"),
    ("certify_unallocated_attempt", BOUNDARY, "SourceLoan::certify",
     "!self.roster.member(label.client) || label.attempt>=self.roster.next", "!self.roster.member(label.client)"),
    ("install_other_slot_context", joined.APPS[0], "Enrollments::install_flushed",
     "slot>=self.rows.len() || self.rows[slot].0!=ctx || !matches!(self.rows[slot].1,Enrollment::Closed)",
     "slot>=self.rows.len() || !matches!(self.rows[slot].1,Enrollment::Closed)"),
    ("install_unmatched_worker", joined.APPS[1], "Enrollments::install_flushed",
     "if writing.registered_owner(&worker).is_none(){return false;}", "let _=writing;"),
)


def attach(boundary_root):
    path = boundary_root.with_name("effects.rs")
    scope = "pub mod owned {"
    anchor = "pub open spec fn assigned_packet<"
    code = joined.once(path.read_text(), scope, scope + "\n" + FACTORY)
    path.write_text(joined.once(code, anchor, ROWS.read_text() + "\n" + anchor))


def negative_controls(work, entries, exports, verus):
    tools = joined.issuer.parent.tools
    for label, name, method, old, new in CONTROLS:
        root, deps = entries[name]
        select = ["--verify-only-module", MODULE] if name == BOUNDARY else ["--verify-root"]
        flags = [*tools.verify_flags(verus, exports, name, deps), *select, "--verify-function", method, root]
        path = root.with_name("effects.rs" if name == BOUNDARY else "protected_enrollment.rs.in")
        joined.issuer.stage.roster.sockets.graph.reg.enrolled.reject(work, path, {label: (old, new)}, flags)
    return sorted(label for label, *_ in CONTROLS)


def rust_controls(work, root, rustc, libraries):
    with tempfile.TemporaryDirectory(dir=work) as tmp:
        return _rust_controls(Path(tmp), root, rustc, libraries)


def _rust_controls(work, root, rustc, libraries):
    lib = work / "libconfined_boundary.rlib"
    search = ["-L", f"dependency={libraries}"]
    base_args = [rustc, "--edition=2021", *search]
    joined.issuer.command([*base_args, "--crate-name", BOUNDARY, "--crate-type=rlib", "--extern",
                           f"vstd={libraries}/libvstd.rlib", "-o", lib, root], work)
    imports = "use confined_boundary::effects::measured_prelude::owned::{Roster,SourceFactory,SourceSeat,with_source_rows};\n"
    cases = {
        "ordinary_scoped_roster": ("fn main(){let mut r=Roster::new(vec![true]);with_source_rows(|a| {let _loan=a.borrow_roster(&mut r);});}", ""),
        "escape_factory": ("fn main(){let _f=with_source_rows(|a| a);}", "lifetime may not live long enough"),
        "cross_factories": ("fn pair<'a>(_:SourceFactory<'a>,_:SourceFactory<'a>){} fn main(){with_source_rows(|a| with_source_rows(|b| pair(a,b)));}", "escapes"),
        "reuse_factory": ("fn main(){let mut r=Roster::new(vec![true]);let mut s=Roster::new(vec![true]);with_source_rows(|a| {let _first=a.borrow_roster(&mut r);let _second=a.borrow_roster(&mut s);});}", "use of moved value"),
        "cross_seats": ("fn change<'a:'b,'b>(a:SourceSeat<'a>)->SourceSeat<'b>{a} fn main(){}", "lifetime may not live long enough"),
    }
    source = work / "brand_probe.rs"
    for name, (body, diagnostic) in cases.items():
        source.write_text(imports + body + "\n")
        result = subprocess.run([*base_args, "--extern", f"confined_boundary={lib}", "--emit=metadata", "--error-format=json", source],
                                cwd=work, capture_output=True, text=True)
        errors = [m for line in result.stderr.splitlines() if (m := json.loads(line)).get("level") == "error"
                  and any(s["is_primary"] and Path(s["file_name"]).name == source.name for s in m["spans"])]
        if diagnostic:
            if not result.returncode or not errors or not all(diagnostic in e["message"] for e in errors):
                raise ValueError(f"unexpected compiler rejection for {name}\n{result.stderr}")
        elif result.returncode:
            raise ValueError("ordinary scoped constructor failed\n" + result.stderr)
    return sorted(name for name, (_, diag) in cases.items() if diag)
