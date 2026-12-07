"""Characterize successful completion of the registered external initiator."""
from pathlib import Path

import stage_certified_socket as certified

HERE = Path(__file__).resolve().parent
LAW = HERE / "registered_client_acceptance.rs.in"
CLIENT = HERE / "registered_client_completion.rs.in"
INPUTS = (Path(__file__), LAW, CLIENT)
CONTROLS = (
    ("refuse_all_registered_replies", "confined_boundary", "noise_nk.rs", "noise_nk", "finish_external_initiator",
     "Some((channel,rx,tx))", "None"),
    ("refuse_a_matching_registered_context", "confined_boundary", "effects.rs", "effects::measured_prelude::owned", "ExternalInitiator::complete",
     "if ctx!=self.ctx ||", "if ctx==self.ctx ||"),
)


def attach(entries):
    root = entries["confined_boundary"][0]
    noise = root.with_name("noise_nk.rs")
    certified.add(noise, "/// The compatibility handshake API", LAW.read_text())
    text = noise.read_text()
    for header, out in (("pub fn finish_initiator<", "result"), ("pub(crate) fn finish_external_initiator<", "out")):
        start = text.index(header)
        pos = text.index("    ensures ", start) + len("    ensures ")
        text = text[:pos] + f"{out}.is_some()==accepts_packet::<P>(i.chaining(),i.transcript_hash(),i.ephemeral(),second@),\n        " + text[pos:]
    noise.write_text(text)
    effects = root.with_name("effects.rs")
    certified.add(effects, "pub open spec fn assigned_packet<", CLIENT.read_text())
    anchor = "requires self.start().generated(),\n        ensures out matches Some((rx,tx,c))"
    replacement = "requires self.start().generated(),\n        ensures out.is_some()==self.will_complete(ctx,*key,*first,*second),\n            out matches Some((rx,tx,c))"
    effects.write_text(certified.joined.once(effects.read_text(), anchor, replacement))
