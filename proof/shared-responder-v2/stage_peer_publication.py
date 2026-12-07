"""Recover only the bytes reported transferred by the registered physical writer."""
from pathlib import Path
import check_classified_dispatch as parent

HERE = Path(__file__).resolve().parent
PREFIX = HERE / "reported_prefix.rs.in"
PUBLISH = HERE / "published_peer_prefix.rs.in"
TRANSPORT = HERE / "peer_transport.rs"
POSTED = HERE / "published_prefix.rs.in"
INPUTS = (Path(__file__), PREFIX, PUBLISH, TRANSPORT, POSTED)
APPS = parent.registered.certified.APPS
once = parent.previous.joined.once


def attach_transport(entries):
    root = entries["issued_outputs"][0]
    root.write_text(once(root.read_text(), "pub mod registered_peer_reader;", "pub mod registered_peer_reader;\npub mod peer_transport;"))
    root.with_name(TRANSPORT.name).write_text(TRANSPORT.read_text())


def attach(entries):
    for app in APPS:
        root = entries[app][0]
        flight = root.with_name("external_flights.rs")
        anchor = "    pub fn status(&self)->(p:Phase)"
        flight.write_text(once(flight.read_text(), anchor, """    pub(crate) fn transferred(&self)->(n:usize)
        ensures n==self.offset(), {self.cursor}
""" + anchor))
        writer = root.with_name("returned_socket_write.rs")
        code = writer.read_text()
        anchor = "pub(super) fn publish_scoped"
        code = once(code, anchor, PREFIX.read_text() + "\n" + anchor)
        at = code.index(anchor)
        scope = once(code[at:], "        ({let oldf=old(parts).application().flights().at(ctx);", """        out.observed@.len()<=52,
        out.observed@==effects::frame(pending.flight()).take(out.observed@.len() as int),
        out.calls@.len()==0 ==> final(parts).application()==old(parts).application(),
        ({let oldf=old(parts).application().flights().at(ctx);""")
        scope = once(scope, "    let empty=Publication", "    assert(effects::frame(pending.flight()).take(0) =~= Seq::<u8>::empty());\n    let empty=Publication")
        anchor = "&&& pair.address()==(slot,ctx)"
        scope = once(scope, anchor, "&&& out.observed@==effects::frame(pending.flight())\n            " + anchor)
        writer.write_text(code[:at] + scope)
        rows = root.with_name("live_row_store.rs")
        code = once(rows.read_text(), "pub(crate) enum Row", POSTED.read_text() + "\npub(crate) enum Row")
        anchor = "            out.calls@.len()>0 ==> ({let ctx=self.address().1;"
        code = once(code, anchor, """            out.observed@.len()<=52,
            out.observed@==enrollment_io::frame(pending.flight()).take(out.observed@.len() as int),
            out.calls@.len()==0 ==> final(parts).application()==old(parts).application() && out.observed@.len()==0,
            out.installed ==> out.observed@==enrollment_io::frame(pending.flight()),
""" + anchor)
        anchor = "                &&& after.origin()==before.origin()"
        code = once(code, anchor, "                &&& before.phase()==FlightPhase::Header && before.offset()==0 && after.offset()==out.observed@.len()\n" + anchor)
        code = once(code, "            let out=InstalledWrite::refused();", """            assert(enrollment_io::frame(pending.flight()).take(0) =~= Seq::<u8>::empty());
            let out=InstalledWrite::refused();""")
        anchor = "    pub(crate) fn publish<'b,"
        code = once(code, anchor, PUBLISH.read_text() + "\n" + anchor)
        anchor = "    pub(crate) fn begin(&mut self,"
        code = once(code, anchor, """    pub(crate) fn prepared_context(&self,slot:usize)->(out:Option<usize>)
        ensures out==if slot<self.records().len() && self.records()[slot as int] is Prepared {
            Some(self.records()[slot as int]->Prepared_0)
        }else{None},
    {
        if slot>=self.rows.len(){return None;}
        match &self.rows[slot]{Row::Prepared(ctx,_,_)=>Some(*ctx),_=>None}
    }

""" + anchor)
        rows.write_text(code)


def attach_native(entries):
    for name in APPS:
        path = entries[name][0].with_name("live_mailbox.rs")
        anchor = "    pub fn return_flush("
        code = once(path.read_text(), "use super::live_row_store::Rows;", "use super::live_row_store::Rows;\npub use super::live_row_store::PublishedPrefix;")
        path.write_text(once(code, anchor, """    pub fn publish_external_prefix(&mut self,slot:usize,host:&mut impl Host,defer:bool)
        ->Option<(bool,PublishedPrefix)> {
        let ctx=self.rows.prepared_context(slot)?;
        self.parts.scheduler().external_phase(ctx)?;
        let (address,pending,place)=self.rows.second(slot)?;
        assert_eq!(ctx,address);
        let (report,bytes)=place.publish_recorded(&mut self.parts,pending,&mut super::source_join::MeasuredHost(host));
        let installed=report.installed && (defer || self.rows.acknowledge(slot,&mut self.parts));
        Some((installed,bytes))
    }

""" + anchor))


CONTROLS = (
    ("capture_another_socket_address", APPS[0], "live_row_store.rs", "live_row_store", "Place::publish_recorded",
     "PublishedPrefix{context:ctx,bytes}", "PublishedPrefix{context:0,bytes}"),
    ("deliver_beyond_read_quota", "issued_outputs", TRANSPORT.name, "peer_transport", "PeerTransport::read",
     "let allowed=if demand<quota{demand}else{quota};", "let allowed=demand;"),
    ("erase_bytes_after_transport_stop", "issued_outputs", TRANSPORT.name, "peer_transport", "PeerTransport::stop",
     "{self.peer.receive(ctx,Transfer::Stopped)}", "{self.available.clear();self.peer.receive(ctx,Transfer::Stopped)}"),
    ("discard_full_failure_prefix", APPS[0], "live_row_store.rs", "live_row_store", "Place::publish_recorded",
     "reported_prefix(&body,transferred)", "reported_prefix(&body,if report.installed {transferred}else{0})"),
    ("reveal_unsent_body_suffix", APPS[1], "returned_socket_write.rs", "returned_socket_write", "reported_prefix",
     "prefix.extend_from_slice(&body[..transferred-4]);", "prefix.extend_from_slice(body);"),
)
