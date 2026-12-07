"""Retain ghost record lengths at the existing padded endpoint returns."""
from pathlib import Path
import runpy
import shutil

HERE = Path(__file__).resolve().parent
PROOF = HERE.parent
BASE = PROOF / "padded-approved-session/stage.py"


def stage(work):
    reader = PROOF / "padded-fixed-read/reader.rs"
    modules = [PROOF / "padded-issued-session/issued.rs", reader,
               PROOF / "packet-authentication-origin/events.rs",
               PROOF / "application-authentication-coverage/coverage.rs", HERE / "origin.rs"]
    approved = PROOF / "padded-approved-session/approved.rs"
    read = PROOF / "padded-client-read/client_read.rs"
    handler = PROOF / "padded-handler/handler.rs"
    lib = runpy.run_path(str(BASE))["stage"](work, client_extension=approved)
    for name, path in zip(("issued", "fixed_read", "packet_events", "coverage", "origin"), modules):
        shutil.copyfile(path, lib.with_name(name + ".rs"))
        with lib.open("a") as f:
            f.write(f"pub mod {name};\n")
    for name, path in (("client", read), ("issued", handler)):
        with lib.with_name(name + ".rs").open("a") as f:
            f.write(path.read_text())
    def ghost(name, anchor, addition, count=1):
        path = lib.with_name(name + ".rs")
        source = path.read_text()
        if source.count(anchor) != count:
            raise ValueError("changed " + name + " ghost contract")
        path.write_text(source.replace(anchor, addition + anchor))
    ghost("receipt", "&& final(output)@.take(n as int)==final(ch).received().last().subrange",
          "&& crate::origin::encoded_len(final(ch).received().last())==n\n            ")
    ghost("client", "&&& p.subrange(4,4+n as int)==m", "&&& crate::origin::encoded_len(p)==n\n                ")
    ghost("client", "&&& raw.subrange(4,4+n as int)==m", "&&& crate::origin::encoded_len(raw)==n\n                ")
    ghost("issued", "&& p.subrange(4,4+record.len() as int)==record@", "&& crate::origin::encoded_len(p)==record.len() ", 2)
    # Observe the precise operand retained in the transport after the original send,
    # without choosing an existential witness or assuming injectivity of seal_model.
    issued = lib.with_name("issued.rs")
    text = issued.read_text()
    start = text.index("pub fn send_response<")
    end = text.index("\n}\n}", start) + 2
    observed = text[start:end]
    changes = [
        ("fn send_response<", "fn observed_send_response<"),
        ("wire:&mut[u8])->", "wire:&mut[u8], operand:&mut Ghost<Seq<u8>>)->"),
        ("&&& records::response_valid", "&&& crate::origin::encoded_len(final(operand)@)==record.len()"
         " && final(operand)@.subrange(4,4+record.len() as int)==record@"
         " && c==P::seal_model(state.transport().send_key(),0,Seq::empty(),final(operand)@)\n            &&& records::response_valid"),
        ("let p=channel.sent().last();", "let p=channel.sent().last();*operand=Ghost(p);"),
    ]
    for before, after in changes:
        if observed.count(before) != 1:
            raise ValueError("changed issued response source")
        observed = observed.replace(before, after)
    issued.write_text(text[:end] + "\n" + observed + text[end:])
    def extract(path, start, end):
        source = path.read_text()
        if source.count(start) != 1 or source.count(end) != 1:
            raise ValueError("changed packet source boundary")
        return source[source.index(start):source.index(end)]
    record = extract(PROOF / "active-record-exchange/exchange.rs", "pub struct Record {", "pub struct Records {")
    fields = extract(PROOF / "application-authentication-bound/events.rs", "pub open spec fn fields<", "pub struct Packets")
    lib.with_name("projection.rs").write_text(
        "use vstd::prelude::*;use confined_boundary::{noise_nk::{Channel,Primitives},composition::Transport};"
        "use crate::packet_events::Fields;verus! {\n" + record + fields + "}\n")
    with lib.open("a") as f:
        f.write("pub mod projection;\n")
    return lib
