"""Join the verified issuer, Noise split and frame-write contracts to the protected roster."""
import tempfile
from pathlib import Path

import stage_issued_keys as keys
import stage_protected_enrollment as roster

HERE = roster.HERE
RECEIPT = HERE / "protected-enrollment-evidence.json"
KEY_RECEIPT = HERE / "issued-keys-evidence.json"
SOURCE = HERE / "single_issuer.rs.in"
RECORD = HERE / "issued_record.rs.in"
INPUTS = (RECEIPT, KEY_RECEIPT, SOURCE, RECORD, Path(__file__))
OWNED = "effects::measured_prelude::owned"
# (label, staged file, Verus module, function, original expression, mutation)
CONTROLS = (
    ("issue_for_other_challenge", "effects.rs", OWNED, "issue_offer",
     "server::start(&mut provider, nonce, &deployment, request, response)?",
     "server::start(&mut provider, &[0u8;32], &deployment, request, response)?"),
    ("release_after_failed_offer", "effects.rs", OWNED, "PendingOffer::write_offer",
     "write_frame(io, &self.offer.body, 176 + offer::MAX_EVIDENCE).ok()?;",
     "let _ = write_frame(io, &self.offer.body, 176 + offer::MAX_EVIDENCE);"),
    ("finish_other_first_flight", "effects.rs", OWNED, "finish_offer",
     "offer.started.finish(first, &mut second)?", "offer.started.finish(&[0u8;48], &mut second)?"),
    ("release_after_failed_second", "effects.rs", OWNED, "PendingSecond::write_second",
     "write_frame(io, &self.flight, 48).ok()?;", "let _ = write_frame(io, &self.flight, 48);"),
)
once = roster.once


def segment(source, start, end):
    lo = source.index(start)
    return source[lo:source.index(end, lo)]


def install(src, donor):
    # The issuer receipt qualifies these modules' erased bodies against the service.
    # Keep the roster's separate, crate-private Channel::owner_link implementation.
    production = roster.prior.prior.parent.ROOT / "tee/boundary/src"
    for name in ("handshake.rs", "server.rs", "noise_nk.rs", "stream.rs"):
        path = src / name
        path.write_text(once(path.read_text(), (production / name).read_text(), (donor / name).read_text()))

    path = src / "effects.rs"
    original = path.read_text()
    stock = (production / "effects.rs").read_text()
    qualified = (donor / "effects.rs").read_text()
    # Use the issued-keys replay's actual write_frame and its small call model.
    io = segment(qualified, "pub trait Io {", "// Includes the actual bytes consumed")
    io += segment(qualified, "pub open spec fn writes(", "pub open spec fn read_outcome(")
    io += segment(qualified, "pub open spec fn committed(", "// The receiver compares the digest")
    original = once(original, segment(stock, "pub trait Io {", "#[derive(Clone,Copy,PartialEq,Eq)]"), io + "\n")
    start, end = "pub fn write_frame<I:", "/// Append one approved attempted write"
    original = once(original, segment(stock, start, end), segment(qualified, start, end))
    record = RECORD.read_text()
    if record not in qualified:
        raise ValueError("different issued-record contract in key witness tree")
    anchor = "pub open spec fn assigned_packet<"
    original = once(original, anchor, record + "\n" + SOURCE.read_text() + "\n" + anchor)
    path.write_text(original)


def stage(work):
    verify_receipt = roster.sockets.graph.reg.receipt
    receipt = verify_receipt(RECEIPT, "ef4946c7fac2f32f9d34c7eecb3d0c1db3a9b4e3d951ca0aaa5e1850c9b65591")
    evidence = verify_receipt(KEY_RECEIPT, "99755cd2bb9680b24c4192022c5e8bbfd9c4c9f255a814c70af9741a539afee0")
    _, entries = roster.stage(work)
    tree = roster.prior.prior.sources.source_tree
    for name, digest in receipt["staged_trees_sha256"].items():
        if tree(entries[name][0].parent) != digest:
            raise ValueError("different protected enrollment source " + name)
    with tempfile.TemporaryDirectory() as tmp:
        donor = Path(tmp)
        keys.stage(donor)
        if tree(donor / "src") != evidence["staged_boundary_sha256"]:
            raise ValueError("different issued Noise key witness tree")
        install(entries["confined_boundary"][0].parent, donor / "src")
    return receipt, entries
