"""Stage the real endpoint contracts and the frozen direction-specific event proof."""
from pathlib import Path
import runpy

HERE = Path(__file__).resolve().parent
BASE = HERE.parent / "padded-active-response-origin"


def stage(work):
    lib = runpy.run_path(str(BASE / "stage.py"))["stage"](work)
    def add(module, anchor, fact):
        path = lib.with_name(module + ".rs")
        source = path.read_text()
        if source.count(anchor) != 1:
            raise ValueError("changed " + module + " endpoint contract")
        path.write_text(source.replace(anchor, fact + anchor))
    add("client", "&&& final(wire).len()==self.approval().max_request+33",
        "&&& next.transport().sent().len()==1 && next.transport().sent()[0].subrange(4,4+m.len() as int)==m\n                &&& crate::origin::encoded_len(next.transport().sent()[0])==m.len()\n"
        "                &&& final(wire)@==padded_packet::packet_frame(final(wire)@.skip(4))\n                ")
    add("issued", "&&& padded.subrange(4,4+n as int)==m",
        "&&& crate::origin::encoded_len(padded)==n\n            ")
    add("issued", "&&& padded.subrange(4,4+m.len() as int)==m",
        "&&& crate::origin::encoded_len(padded)==m.len()\n                "
        "&&& wire.len()==self.request_limit()+33 && wire@==packet_game::packet_frame(wire@.skip(4))\n                ")
    # Reuse the complete tracked occurrence and coverage proof at the opposite sites.
    src = (BASE / "origin.rs").read_text().split("pub enum Occurrence", 1)[1]
    directional, weighted = src.split("pub proof fn weighted", 1)
    for before, after in [("SendR", "SendI"), ("ReceiveI", "ReceiveR"), ("InitiatorReceives", "ResponderReceives"),
                          ("response_key", "request_key"), (".t2", ".t1"), ("Issued", "Approved")]:
        directional = directional.replace(before, after)
    body = (HERE / "request.rs").read_text().rstrip()
    lib.with_name("request_origin.rs").write_text(body[:-1] + "\npub enum Occurrence" + directional + "pub proof fn weighted" + weighted)
    with lib.open("a") as out:
        out.write("pub mod request_origin;\n")
    return lib


def dynamic(work,native):
    import shutil
    work.mkdir()
    app = HERE.parent / "padded-interleaved-application/check.py"
    lib, paths = runpy.run_path(str(app))["stage"](work,native)
    shutil.copyfile(HERE / "admission.rs",lib.with_name("admission.rs"))
    with lib.open("a") as out:
        out.write("pub mod admission;\n")
    return lib
