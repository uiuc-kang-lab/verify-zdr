"""Attach the issued CryptoVerif responder-output decoder and private handoff."""
from pathlib import Path
import re

import check_issued_delivery_cut as cut

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "opaque_challenger.rs"
PROGRAM = HERE / "opaque_program.rs.in"
INPUTS = (Path(__file__), SOURCE, PROGRAM)
GAME = "f56409a051cd3c340b21a9a8367d1ea10be415017368141ce264af87538be513"
RECEIPT = "bf761c1107fa20f700300c7ed8c758322f34502c604937d9d189196a507e9f47"


def pin():
    if cut.game_digest() != GAME or cut.base.sha(cut.membership.PARENT) != RECEIPT:
        raise ValueError("different issued CryptoVerif responder game or receipt")
    game = cut.membership.issued.generate()
    compact = "".join(re.sub(r"\(\*.*?\*\)", "", game, flags=re.S).split())
    for declaration in ("constOk:bitstring.", "funLeak(key_t,key_t):bitstring."):
        if compact.count(declaration) != 1:
            raise ValueError("different issued status declaration")
    return GAME, RECEIPT


def attach(entries):
    root = entries["issued_outputs"][0]
    marker = "pub mod public_second_writer;"
    source = root.read_text()
    if source.count(marker) != 1:
        raise ValueError("different issued output module tree")
    root.write_text(source.replace(marker, marker + "\npub mod opaque_challenger;"))
    root.with_name(SOURCE.name).write_text(SOURCE.read_text())


def attach_service(entries):
    root = entries["issued_outputs"][0]
    source = root.with_name(SOURCE.name)
    if "pub mod opaque_record_service;" not in root.read_text() or source.read_bytes() != SOURCE.read_bytes():
        raise ValueError("different middle/service module inputs")
    source.write_text(source.read_text() + "\n" + PROGRAM.read_text())


PROGRAM_CONTROLS = (
    ("reverse_opaque_service_keys", "issued_outputs", SOURCE.name, "opaque_challenger", "RecordSlot::handoff",
     "ctx,m.receive,m.send,p.primitive", "ctx,m.send,m.receive,p.primitive"),
    ("replace_installed_response_bound", "issued_outputs", SOURCE.name, "opaque_challenger", "RecordSlot::handoff",
     "p.handler,p.request,p.response", "p.handler,p.request,p.request"),
)


CONTROLS = (
    ("reverse_encoded_split", "issued_outputs", SOURCE.name, "opaque_challenger", "read_status",
     "Status::Leak(rx,tx)\n    };", "Status::Leak(tx,rx)\n    };"),
    ("accept_handoff_on_failed_flush", "issued_outputs", SOURCE.name, "opaque_challenger", "Slot::handoff",
     "!matches!(self.cursor.status(),Phase::Flushed)", "!matches!(self.cursor.status(),Phase::Flushed|Phase::Failed)"),
    ("retain_for_wrong_first", "issued_outputs", SOURCE.name, "opaque_challenger", "Slot::handoff",
     " || !same_bytes(first,&self.first)", ""),
    ("cross_wire_second_tuple", "issued_outputs", SOURCE.name, "opaque_challenger", "wire_result",
     "status:bytes})", "status:Vec::new()})"),
    ("accept_second_context", "issued_outputs", SOURCE.name, "opaque_challenger", "respond",
     "let wire=game.responder(ctx,first);", "let wire=game.responder(0,first);"),
)
