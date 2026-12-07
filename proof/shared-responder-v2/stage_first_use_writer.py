"""Compare both registered socket writers with their shared public cursor."""
from pathlib import Path
import check_peer_delivery as baseline

HERE = Path(__file__).resolve().parent
CURSOR = HERE / "public_second_writer.rs"
WRITER = HERE / "first_use_writer.rs"
INPUTS = (Path(__file__), CURSOR, WRITER)
APPS = baseline.publication.APPS
once = baseline.previous.joined.once


def attach(entries):
    root = entries["issued_outputs"][0]
    marker = "pub mod peer_transport;"
    root.write_text(once(root.read_text(), marker, marker + "\npub mod public_second_writer;"))
    root.with_name(CURSOR.name).write_text(CURSOR.read_text())
    for app in APPS:
        root = entries[app][0]
        marker = "pub mod external_flights;"
        root.write_text(once(root.read_text(), marker, marker + "\npub mod first_use_writer;"))
        root.with_name(WRITER.name).write_text(WRITER.read_text())
        socket = root.with_name("external_socket.rs.in")
        marker = "            out.is_some()==(old(self).flights().at(ctx)"
        socket.write_text(once(socket.read_text(), marker, """            old(self).flights().at(ctx) matches Some(f) ==> ({
                let t=final(self).flights().at(ctx).unwrap();
                &&& final(self).flights().at(ctx).is_some() && t.offset()==f.offset() && t.origin()==f.origin()
                &&& t.phase()==if f.phase()==FlightPhase::Flushed{FlightPhase::Taken}else{f.phase()}
            }),
""" + marker))
        source = root.with_name("protected_enrollment.rs.in")
        marker = "                &&& x.valid() && x.source==c && x.peer.valid()"
        source.write_text(once(source.read_text(), marker, """                &&& old(self).application().flights().at(ctx).is_some() && old_f.phase()==FlightPhase::Flushed
""" + marker))
        row = root.with_name("live_row_store.rs")
        marker = "            out matches Some(x) ==> x.valid() && x.source==old(self).records()[slot as int]->Bound_2"
        row.write_text(once(row.read_text(), marker, """            out matches Some(x) ==> (old(parts).application().flights().at(x.source.address().1) matches Some(f) && f.phase()==FlightPhase::Flushed),
""" + marker))


CONTROLS = (
    ("release_public_claim_on_complete_bytes", "issued_outputs", CURSOR.name, "public_second_writer", "Cursor::step",
     "if !matches!(self.phase,Phase::Flushed) {return Observation::Claim(false);}",
     "if self.transferred!=52 {return Observation::Claim(false);}"),
    ("forget_registered_source_offset", "issued_outputs", CURSOR.name, "public_second_writer", "Cursor::step",
     "self.transferred=next;", "self.transferred=n;"),
    ("stop_registered_socket_on_success", APPS[0], WRITER.name, "first_use_writer", "step",
     "app.second_return(ctx,ok)", "app.second_return(ctx,!ok)"),
    ("suppress_actual_registered_claim", APPS[1], WRITER.name, "first_use_writer", "step",
     "let worker=app.take_external(ctx,Destination::Registered(label));",
     "let worker=if ctx==0 {None}else{app.take_external(ctx,Destination::Registered(label))};"),
)
