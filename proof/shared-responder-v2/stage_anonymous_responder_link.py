"""Compare the current anonymous model row to the measured responder's private HKDF evaluation."""
from pathlib import Path

HERE = Path(__file__).resolve().parent
SOURCE = HERE / "anonymous_responder_link.rs"
CRATE = "anonymous_responder_link"
DEPS = ('tokenizer_std_specs', 'confined_inference', 'confined_boundary', 'confined_producer', 'query_driver', 'wire_origin', 'issued_inputs', 'application_frame', 'issued_outputs', 'external_continuation', 'public_external', 'run_custody', 'approved_first', 'client_stream_io', 'client_stream', 'owned_application', 'responder_origin')
INPUTS = (Path(__file__), SOURCE)


def expose(root):
    # These are facts the unchanged Run::anonymous_traffic call already proves.
    path = root.with_name("anonymous_selected.rs")
    text = path.read_text()
    edits = (
        ("        out.0 matches Some((_,o)) ==> o==Owner::Missing,",
         "        out.0 matches Some((_,o)) ==> o==Owner::Missing && final(run).raw()==old(run).raw().push(final(run).raw().last()),\n"
         "        out.0.is_none() ==> final(run).raw()==old(run).raw(),"),
        ("            &&& model_at(old(run).slots(),ctx,m)",
         "            &&& out.0==Some((Answer::External(v.record.slot().material().second),Owner::Missing))\n"
         "            &&& v.record.slot().cursor().phase()==issued_outputs::public_second_writer::Phase::Header\n"
         "            &&& v.record.slot().cursor().offset()==0\n"
         "            &&& v.record.slot().cursor().wire()==confined_boundary::effects::frame(v.record.slot().material().second@)\n"
         "            &&& model_at(old(run).slots(),ctx,m)"),
    )
    for old, new in edits:
        if text.count(old) != 1:
            raise ValueError("different selected route assertion")
        text = text.replace(old,new)
    path.write_text(text)


def attach(work, entries):
    expose(entries["owned_application"][0])
    folder=work / CRATE
    folder.mkdir()
    dest=folder / SOURCE.name
    dest.write_bytes(SOURCE.read_bytes())
    entries[CRATE]=(dest,DEPS)


CONTROLS = (
    ("substitute_only_the_public_responder_frame", CRATE, SOURCE.name, None, "keys",
     "row.1 matches Some(r) && origin::emitted(origin::actual(c),r)",
     "row.1 matches Some(issued_outputs::Reply::Second(p,_)) && p.frame@==effects::frame(c.transcript()[1])"),
    ("splice_a_different_measured_offer", CRATE, SOURCE.name, None, "compare",
     "prior_offer(history,profile) && offered(history,profile,w.original().encoded())", "prior_offer(history,profile)"),
    ("ignore_different_returned_cancellation_polls", CRATE, SOURCE.name, None, "compare",
     "|| (a.plain.is_some() && b.plain==a.plain && exists|i:int| #[trigger] selected::different_return(p,q,i))", ""),
    ("grant_both_services_before_a_successful_flush", CRATE, SOURCE.name, None, "compare",
     "48,out.reports.is_some())", "48,true)"),
    ("confuse_the_two_private_traffic_keys", CRATE, SOURCE.name, None, "keys",
     "ensures m.receive@==c.receive_key(),m.send@==c.send_key()", "ensures m.receive@==c.send_key(),m.send@==c.receive_key()"),
    ("use_protected_status_as_matching_key_evidence", CRATE, SOURCE.name, None, "write",
     "matching(run.raw().last(),c) ==> (raw.receive()==worker.channel().receive_key()", "true ==> (raw.receive()==worker.channel().receive_key()"),
)
