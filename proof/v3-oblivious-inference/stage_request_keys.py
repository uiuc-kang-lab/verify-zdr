"""Verify the contiguous V3 request writer in the handshake proof crate."""
from pathlib import Path
import shutil


def stage(work, once, boundary=None):
    here = Path(__file__).resolve().parent
    proof = here.parent
    if boundary is None:
        codec = (proof / "padded-record/codec.rs").read_text()
        codec = once(codec, "use vstd::prelude::*;", "use alloc::vec::Vec;\nuse vstd::prelude::*;")
        operations = (proof / "padded-channel-operations/operations.rs").read_text()
    else:
        codec = (boundary / "padded-record/codec.rs").read_text()
        operations = (boundary / "src/operations.rs").read_text()
        if operations.count((here / "uniform_unpack.rs").read_text()) != 1:
            raise ValueError("the strengthened boundary requires the candidate unpacker")
    (work / "request_codec.rs").write_text(codec)
    shutil.copyfile(proof / "padded-delivery-receipt/receipt.rs", work / "receipt.rs")
    operations = once(operations, '#[path="../padded-record/codec.rs"] mod codec;',
                      '#[path="request_codec.rs"] mod codec;')
    anchor = "    ensures zero(final(scratch)@),!ok ==> zero(final(wire)@),"
    operations = once(operations, anchor, anchor + """
        ok ==> send_ready(*k,cap,record@,old(scratch).len() as nat,old(wire).len() as nat),
        send_ready(*k,cap,record@,old(scratch).len() as nat,old(wire).len() as nat)
            && !old(ch).failed() && !old(ch).send_used() ==> ok,""")
    (work / "operations.rs").write_text(operations + (here / "request_encoding.rs").read_text())
    with (work / "lib.rs").open("a") as out:
        out.write("\nextern crate self as confined_boundary;\npub mod operations;\npub mod receipt;\n")
    approved = (proof / "padded-approved-session/approved.rs").read_text()
    anchor = "                &&& final(wire)@.skip(4)==P::seal_model(self.transport().send_key()"
    approved = once(approved, anchor, """                &&& final(wire)@==padded_effects::frame(final(wire)@.skip(4))
                &&& next.transport().sent()[0]==padded_ops::request_plain(m,self.approval().max_request)
""" + anchor)
    anchor = "proof {assert(ch.sent()[0]==ch.sent().last());}"
    approved = once(approved, anchor, """proof {
            assert(ch.sent()[0]==ch.sent().last());
            padded_ops::request_encoding(ch.sent()[0],record,self.max_request);
        }""")
    fits = """body.len()<=self.approval().max_request && old(original).len()==self.approval().max_request+9 &&
            old(scratch).len()==self.approval().max_request+13 && old(wire).len()==self.approval().max_request+33"""
    fresh = "!self.transport().failed() && !self.transport().send_used()"
    approved = once(approved, "            next.is_none() ==>", f"""            next is Some ==> {fits},
            {fresh} && {fits} ==> next is Some,
            next.is_none() ==>""")
    writer = (here / "contiguous_request.rs").read_text()
    writer = once(writer, "            match result {", f"""            {fresh} ==>
                ((result!=Err(padded_effects::Error::Protocol))==({fits})),
            match result {{""")
    anchor = "                    &&& final(wire)@==padded_effects::frame(cipher)"
    writer = once(writer, anchor, anchor + """
                    &&& cipher==P::seal_model(self.transport().send_key(),0,Seq::empty(),
                        padded_ops::request_plain(padded_packet::request(id@,body@),self.approval().max_request))""")
    with (work / "client.rs").open("a") as out:
        out.write(approved + writer)
