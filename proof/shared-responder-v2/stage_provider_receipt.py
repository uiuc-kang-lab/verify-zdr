"""Read the original selected response and receipt writer around its genuine registered finish."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
INPUTS = ("stage_provider_receipt.py", "provider_receipt_lane.rs.in", "provider_receipt_ledger.rs.in", "provider_receipt_route.rs.in")
DELTAS = {"application_scheduler": 3, "mixed_receipt": 0, "authenticated_receipt_route": 1}


def replace(path, old, new, count=1):
    text = path.read_text()
    if text.count(old) != count:
        raise ValueError("different provider receipt source at " + old)
    path.write_text(text.replace(old, new))


def append(path, name):
    with path.open("a") as out:
        out.write("\n" + (HERE / name).read_text() + "\n")


def legacy(root):
    frame = root.with_name("application_frame.rs")
    method = """    pub(crate) fn receipt_bytes(&self)->(bytes:[u8;32])
        requires self.valid(),self.phase()==Phase::Receipt,
        ensures bytes@==self.wire().skip(4),
    {
        let mut bytes=[0u8;32];
        bytes.copy_from_slice(&self.bytes[4..]);
        assert(bytes@ =~= self.wire().skip(4));
        bytes
    }

"""
    anchor = "    pub fn pending(&self) -> (pending: &[u8])"
    replace(frame, anchor, method + anchor)
    append(root.with_name("application_lane.rs"), "provider_receipt_lane.rs.in")
    ready = """    pub closed spec fn response_ready(&self)->bool {
        let l=self.owner.inner.owned_lane(Side::Client,self.attempt);
        l matches Some(lane) && lane.stage()==Stage::Reading(application_frame::Phase::Response)
            && lane.read_cut()==Some(ReadStatus::Ready)
    }
"""
    anchor = "    pub closed spec fn receipt_wire(&self)->Seq<u8>"
    replace(root, anchor, ready + anchor)
    for row in ("old(self)", "prior"):
        anchor = "                &&& row.0.channel==Input::InitiatorReceive && row.0.session==" + row + ".attempt_id()"
        replace(root, anchor, "                &&& " + row + ".response_ready()\n" + anchor)
    anchor = "pub open spec fn routed_private<"
    law = """pub open spec fn opened_response<X:ResidentPrimitives>(key:Seq<u8>,cipher:Seq<u8>,id:Seq<u8>,limit:usize)->bool {
    let p=X::open_model(key,0,Seq::empty(),cipher);
    &&& p.is_some()
    &&& records::response_valid(p.unwrap(),id,limit) && p.unwrap().len()+16==cipher.len()
}
"""
    replace(root, anchor, law + anchor)
    anchor = "&&& prior.response_ready()"
    replace(root, anchor, anchor + "\n                &&& opened_response::<X>(prior.receiver().receive_key(),cipher,prior.id(),prior.limit())")
    anchor = "        assert(routed_private(prior,conv,op,result));"
    replace(root, anchor, """        proof {prior.receiver().packet_operations(prior.prefix(Side::Client).skip(4),Seq::empty());}
""" + anchor)
    append(root.parent / "private_ports" / "ideal_port_events.rs", "provider_receipt_ledger.rs.in")


def mixed(root):
    path = root.with_name("receipt_origin.rs")
    anchor = "            &&& o.seat()==seat && o.endpoint()=="
    replace(path, anchor, """            &&& prior.response_ready()
            &&& application_scheduler::opened_response::<X>(prior.receiver().receive_key(),prior.prefix(Side::Client).skip(4),prior.id(),prior.limit())
""" + anchor)


def route(root):
    anchor = "                &&& o.wire()==next.receipt_wire()"
    replace(root, anchor, """                &&& prior.response_ready()
                &&& application_scheduler::opened_response::<X>(prior.receiver().receive_key(),prior.prefix(application_scheduler::application_lane::Side::Client).skip(4),prior.id(),prior.limit())
""" + anchor, 2)
    append(root, "provider_receipt_route.rs.in")
