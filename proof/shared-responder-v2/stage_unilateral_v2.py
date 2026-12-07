"""Expose the actual selected V2 receipt writer and its installed private recipient."""
from pathlib import Path
import shutil

HERE = Path(__file__).resolve().parent
INPUTS = (Path(__file__), HERE / "v2_recipient.rs")
BODIES = 1


def mixed(root):
    key = "        observed(*old(io),*final(io),socket,old(app).receipt_window(socket),r),"
    extra = """
        r.is_some() ==> final(app).receipt_writer(socket).is_some(),
        old(app).receipt_window(socket).is_none() ==> *final(app)==*old(app),
        socket<old(app).seats().len() ==> final(app).seats()[socket as int].port()==old(app).seats()[socket as int].port(),
        old(app).receipt_window(socket)==Some((false,Seq::empty())) ==>
            (final(app).receipt_writer(socket) matches Some(w) && w.part()!=Part::Done),
"""
    s = root.read_text()
    if s.count(key) != 1:
        raise ValueError("unexpected V2 receipt postcondition")
    root.write_text(s.replace(key, key + extra))


def route(root):
    name = "v2_recipient"
    module = root.with_name(name + ".rs")
    if module.exists() or "pub mod v2_recipient;" in root.read_text():
        raise ValueError("V2 recipient already attached")
    shutil.copyfile(HERE / module.name, module)
    with root.open("a") as out:
        out.write("\npub mod v2_recipient;\n")
