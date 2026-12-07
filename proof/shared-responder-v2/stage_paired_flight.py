"""Identify the complete measured second-flight returns under the same adaptive host."""
from pathlib import Path

import check_joined_issuer as joined

HERE = Path(__file__).resolve().parent
PAIR = HERE / "paired_measured_flight.rs.in"
PUBLICATION = HERE / "published_flight_calls.rs.in"
INPUTS = (Path(__file__), PAIR, PUBLICATION)


def attach(entries):
    path = entries["confined_boundary"][0].with_name("effects.rs")
    anchor = "pub open spec fn assigned_packet<"
    path.write_text(joined.once(path.read_text(), anchor, PAIR.read_text() + "\n" + anchor))
    for app in joined.APPS:
        path = entries[app][0].with_name("returned_socket_write.rs")
        src = joined.once(path.read_text(), "use confined_boundary::effects::{self, measured_prelude::owned::flight_return};",
                          "use confined_boundary::effects::{self, measured_prelude::owned::{self as measured, flight_return}};")
        anchor = "pub struct Publication<W>"
        src = joined.once(src, anchor, PUBLICATION.read_text() + "\n" + anchor)
        anchor = "        flight_return(Seq::empty(),out.calls@,out.observed@,body@,48,out.worker.is_some()),"
        src = joined.once(src, anchor, anchor + "\n        measured::legal_transfers(out.calls@),out.observed@==measured::physical_bytes(out.calls@),")
        anchor = "    proof {outcome(calls,body@,worker.is_some());}"
        src = joined.once(src, anchor, anchor + "\n    proof {publication_bytes(calls);publication_transfers(calls);}")
        path.write_text(src)
        plan = entries[app][0].with_name("protected_enrollment.rs.in")
        anchor = "                &&& owned::flight_return(Seq::empty(),out.calls@,out.observed@,pending.flight(),48,out.installed)"
        plan.write_text(joined.once(plan.read_text(), anchor, anchor + "\n                &&& owned::legal_transfers(out.calls@) && out.observed@==owned::physical_bytes(out.calls@)"))

CONTROL = (
    "different_host_rules", "confined_boundary", "effects.rs", "effects::measured_prelude::owned", "paired_flight_returns",
    "follows_flight_host(a,host),follows_flight_host(b,host),legal_transfers(a),legal_transfers(b)",
    "follows_flight_host(a,host),true,legal_transfers(a),legal_transfers(b)",
)
