"""Attach the one-enrollment, delivery-gated registered request and receipt path."""
from pathlib import Path

import check_peer_delivery as parent
from stage_certified_socket import add

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "deferred_delivery.rs"
TICKET = HERE / "deferred_ticket.rs.in"
RECEIPT = HERE / "registered_receipt.rs.in"
EXCHANGE = HERE / "registered_exchange.rs"
INPUTS = (Path(__file__), SOURCE, TICKET, RECEIPT, EXCHANGE)
once = parent.previous.joined.once


def attach(entries):
    boundary = entries["confined_boundary"][0].with_name("effects.rs")
    add(boundary, "pub open spec fn assigned_packet<", RECEIPT.read_text())
    anchor = "            flight_return(old(io).log(),final(io).log(),final(io).observed().skip(old(io).observed().len() as int),\n                self.flight(),48,out.is_some()),"
    boundary.write_text(once(boundary.read_text(), anchor, anchor + """
            extension(old(io).observed(),final(io).observed(),frame(self.flight())),
            out.is_some() ==> final(io).observed()==old(io).observed()+frame(self.flight()),"""))
    inputs = entries["issued_inputs"][0]
    inputs.write_text(once(inputs.read_text(), "fn encode<'a>(", "pub fn encode<'a>("))
    outputs = entries["issued_outputs"][0]
    add(outputs, "    pub fn new(game:G,sink:S)", """    pub fn normalized_history(&self)->(h:&first_publications::History)
        requires self.consistent(),ensures h.valid() && h.events()==self.events(),
    {&self.history}""")
    stack = outputs.parent
    outputs.write_text(once(outputs.read_text(), "pub mod peer_transport;", "pub mod peer_transport;\npub mod registered_exchange;"))
    (stack / EXCHANGE.name).write_bytes(EXCHANGE.read_bytes())
    link = stack / "classified_reply.rs"
    add(link, "use super::*;", '#[path="deferred_delivery.rs"]\npub mod deferred_delivery;')
    (stack / SOURCE.name).write_bytes(SOURCE.read_bytes())
    transport = stack / "peer_transport.rs"
    add(transport, "    pub fn complete(", TICKET.read_text())
    anchor = "            old(self).source().len()<52 ==> out.is_none(),"
    transport.write_text(once(transport.read_text(), anchor, anchor + """
            if ctx==old(self).peer().address() && old(self).peer().state()==ReadStatus::Ready {
                final(self).peer().state()==ReadStatus::Taken
            }else{*final(self)==*old(self)},"""))


CONTROLS = (
    ("credit_peer_for_foreign_receipt", "issued_outputs", EXCHANGE.name, "registered_exchange", "returned",
     "receipt:Some(received)", "receipt:Some(true)"),
    ("suppress_genuine_receipt", "confined_boundary", "effects.rs", "effects::measured_prelude::owned", "AwaitReceipt::accept",
     "crate::same_digest(&digest,&self.digest)", "false"),
    ("skip_client_receipt_flush", "confined_boundary", "effects.rs", "effects::measured_prelude::owned", "AddressedReply::receive",
     "write_frame(io,&digest,32).ok()?;", ""),
    ("route_classified_worker_to_zero", "issued_outputs", SOURCE.name, "issuer_mailbox::issuer_replies::classified_reply::deferred_delivery", "Mail::deferred",
     "Deferred::External(ExternalWrite{ctx,pending})", "Deferred::External(ExternalWrite{ctx:0,pending})"),
    ("accept_unrelated_receipt", "confined_boundary", "effects.rs", "effects::measured_prelude::owned", "AwaitReceipt::accept",
     "crate::same_digest(&digest,&self.digest)", "true"),
    ("read_response_from_other_stream", "confined_boundary", "effects.rs", "effects::measured_prelude::owned", "AddressedReply::receive",
     "if !crate::policy::same_bytes(wire,self.reply.ciphertext())", "if false"),
    ("spend_foreign_context_ticket", "confined_boundary", "effects.rs", "effects::measured_prelude::owned", "SourceAuthorized::relay_registered",
     "if ticket.ctx!=self.completed.ctx", "if false"),
    ("publish_bytes_from_prior_write", "issued_outputs", SOURCE.name, "issuer_mailbox::issuer_replies::classified_reply::deferred_delivery", "ExternalWrite::publish",
     "let sent=&io.emitted()[begin..];", "let sent=io.emitted();"),
    ("seal_on_other_peer_context", "issued_outputs", "peer_transport.rs", "peer_transport", "PeerTransport::ticket",
     "let (_,_,client)=self.complete(ctx)?;", "let (_,_,client)=self.complete(0)?;"),
)
