"""Stage the public-prediction comparison next to its fixed-bit application."""
import shutil

import check_application_reads as parent

HERE = parent.HERE
RECEIPT = HERE / "application-reads-evidence.json"
DUMMY = parent.parent.DUMMY
APP = "committed_application"
once = parent.stage.once


def stage(work):
    sources = parent.parent
    receipt = sources.previous.parent.reg.receipt(
        RECEIPT, "f21b09140a5a6ffe535e4fe47a7947abcc613379aed40b9935347bf70277f002")
    _, entries = parent.stage.stage(work)
    if {n: parent.base.sha(p) for n, (p, _) in entries.items()} != receipt["staged_source_sha256"]:
        raise ValueError("different framed application graph")
    for name, digest in receipt["staged_trees_sha256"].items():
        if sources.source_tree(entries[name][0].parent) != digest:
            raise ValueError("different framed application tree " + name)

    src = work / APP
    original, _ = entries["owned_application"]
    shutil.copytree(original.parent, src)
    root = src / (APP + ".rs")
    (src / original.name).rename(root)
    entries[APP] = (root, list(entries))
    for name in ("socket_prediction.rs", "socket_comparison.rs"):
        shutil.copyfile(HERE / name, src / name)
    if parent.base.sha(DUMMY) != "353231d19e673ba99a618e77fe1ec6c7598715f4f3cf1a4d5d6c03ae1fac39c4":
        raise ValueError("different fixed-bit canonical records")
    canonical = DUMMY.read_text()
    spec = canonical[canonical.index("#[derive"):canonical.index("pub open spec fn synthetic_id")]
    builder = canonical[canonical.index("pub fn from_length"):canonical.index("pub fn send<")]
    (src / "canonical_record.rs.in").write_text("verus! {\n" + spec + builder + "}\n")

    s = once(root.read_text(), "pub mod owned_records;", """pub mod owned_records;
pub mod socket_prediction;
#[cfg(verus_keep_ghost)] pub mod socket_comparison;
use socket_prediction::{Prediction, Role};
#[cfg(verus_keep_ghost)] use socket_prediction::dummy;""")
    s = once(s, "    ep:Endpoint,socket:", "    prediction:Prediction,ep:Endpoint,socket:")
    s = once(s, "impl Order {", """impl Order {
    pub closed spec fn prediction(&self)->Prediction {self.prediction}
    pub open spec fn request_packet(&self)->Seq<u8> {
        dummy(Role::Request,self.prediction().size(Role::Request,self.ep().request))
    }
    pub open spec fn response_packet(&self)->Seq<u8> {
        dummy(Role::Response,self.prediction().size(Role::Response,self.ep().response))
    }""")
    s = once(s, "self.request().len()+16", "self.request_packet().len()+16")
    s = once(s, "v@==self.request()", "v@==self.request_packet()")
    s = once(s, "self.produced().bytes().len()+16", "o.response_packet().len()+16")
    s = once(s, "v@==self.produced().bytes()", "v@==o.response_packet()")
    s = once(s, "    hub:Sockets", "    prediction:Prediction,hub:Sockets")
    root.write_text(s)

    steps = src / "application_steps.rs.in"
    s = once(steps.read_text(), "    pub closed spec fn hub", """    pub closed spec fn prediction(&self)->Prediction {self.prediction}
    pub closed spec fn hub""")
    s = once(s, "epochs:usize,attempts:usize)->(s:Self)", "epochs:usize,attempts:usize,prediction:Prediction)->(s:Self)")
    s = once(s, "ensures s.valid(),", "ensures s.prediction()==prediction,s.valid(),")
    s = once(s, "{Self{hub:Sockets", "{Self{prediction,hub:Sockets")
    # Every step preserves the initial public choice. The order carries it across
    # interleaving, including a response generated after another socket opens.
    s = s.replace("ensures final(self).valid()", "ensures final(self).prediction()==old(self).prediction(),final(self).valid()")
    s = once(s, "&&& w.order().cut()==final(self).log()", "&&& w.order().prediction()==old(self).prediction()\n                &&& w.order().cut()==final(self).log()")
    s = once(s, "let mut copy=Vec::new();copy.extend_from_slice(&record);assert(copy@ =~= record@);",
             "let copy=self.prediction.packet(Role::Request,ep.request);\n        let ghost query=copy@;")
    s = once(s, "raw.1.unwrap()->Request_2@,record@", "raw.1.unwrap()->Request_2@,query")
    s = once(s, "let order=Order{ep,socket", "let order=Order{prediction:self.prediction,ep,socket")
    s = once(s, "let mut bytes=Vec::new();bytes.extend_from_slice(p.bytes_ref());assert(bytes@ =~= p.bytes());",
             "let bytes=w.order.prediction.packet(Role::Response,ep.response);\n        let ghost query=bytes@;")
    s = once(s, "row.1.unwrap()->Response_2@,p.bytes()", "row.1.unwrap()->Response_2@,query")
    s = once(s, "records::validate_response(r.produced.bytes_ref(),&w.order.id,ep.response as usize).is_some()",
             "w.order.private_status(&r.produced).is_some()")
    steps.write_text(s + """
verus! {
impl Order {
    fn private_status<H:Checkpoint>(&self,p:&Produced<H>)->(status:Option<u8>)
        requires self.valid(),p.valid(self.request(),self.ep().response),
        ensures status==Some(p.bytes()[9]),
    {
        records::validate_response(p.bytes_ref(),&self.id,self.ep.response as usize)
    }
}
}
""")
    reads = src / "application_input_steps.rs.in"
    s = reads.read_text().replace("ensures final(self).valid()", "ensures final(self).prediction()==old(self).prediction(),final(self).valid()")
    reads.write_text(s)
    return receipt, entries
