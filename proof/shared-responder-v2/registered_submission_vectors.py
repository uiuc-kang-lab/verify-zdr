"""Use a live enrollment ticket at the external socket's authenticated request."""
import json

import stage_registered_submission as stage

HERE = stage.HERE
VECTORS = HERE / "registered_submission_vectors.rs.in"
TICKET = HERE / "registered_ticket_vectors.rs.in"
EXPECTED = "registered submission at authenticated arrival, seven refusal schedules per dispatcher, and a foreign enrollment still usable"
once = stage.once


def fixture():
    src = stage.paired.vectors.fixture()
    src = once(src, "struct Function;", """thread_local!{static CALLS:std::cell::Cell<usize>=std::cell::Cell::new(0);}
struct Function;""")
    invocation = '        assert_eq!(request,b"registered");'
    src = once(src, invocation, "        CALLS.with(|c|c.set(c.get()+1));\n" + invocation)

    existing = stage.sockets.graph.ENROLLED.read_text()
    prepare = existing[existing.index("pub(super) fn connection("):existing.index("pub(super) fn check(")]
    prepare = once(prepare, "pub(super) fn connection(", "fn prepare(")
    prepare = once(prepare, "->(super::Lane,owned::ExternalGrant,Vec<u8>)",
                   "->(super::Lane,owned::Ready<Toy,Function>,owned::Ticket<Toy>,Vec<u8>)")
    prepare = once(prepare, "    let grant=owned::external_grant(&mut owner,ticket,&request).unwrap();", "")
    prepare = once(prepare, "},grant,request)", "},owner,ticket,request)")
    receipt = existing[existing.index("    let mut sent=Vec::new();"):existing.rindex("}")]
    connected = once(TICKET.read_text(), "        CHECK_RECEIPT", receipt.rstrip())
    anchor = "pub(super) fn check(mut peer:"
    src = once(src, anchor, prepare + connected + "\n" + anchor)

    anchor = "pub(super) fn connection(d:super::Deployment)"
    src = once(src, anchor, """pub(super) fn pending_ticket(d:super::Deployment)->(Lane,impl FnOnce(external_continuation::IssuedPeer,usize)){
    enrolled::connected(d,256,256)
}
""" + anchor)
    cases = VECTORS.read_text()
    src = once(src, "mod predicted {", once(cases, "/* prediction */", "") + "\nmod predicted {")
    anchor = "use committed_application::socket_prediction::Prediction;"
    src = once(src, anchor, anchor + "\n" + once(cases, "/* prediction */", "Prediction{request_body:3,response_body:3},"))
    anchor = "    predicted::paired_external(&d,&model);"
    return once(src, anchor, f"""    packet_arrival(&d,&model);
    predicted::packet_arrival(&d,&model);
    println!({json.dumps(EXPECTED)});
{anchor}""")
