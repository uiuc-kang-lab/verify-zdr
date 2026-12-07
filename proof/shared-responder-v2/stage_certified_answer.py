"""Preserve the scoped authorization through the existing response seal and receipt."""
from pathlib import Path

import check_socket_origin as origin

HERE = Path(__file__).resolve().parent
BOUNDARY = HERE / "certified_packet.rs.in"
PEER = HERE / "certified_peer.rs.in"
SOCKET = HERE / "certified_answer.rs.in"
RELEASE = HERE / "packet_release.rs.in"
APPS = origin.stage.APPS
INPUTS = (Path(__file__), BOUNDARY, PEER, SOCKET, RELEASE)


def attach(entries):
    effects = entries["confined_boundary"][0].with_name("effects.rs")
    anchor = "pub open spec fn assigned_packet<"
    effects.write_text(origin.joined.once(effects.read_text(), anchor, BOUNDARY.read_text() + "\n" + anchor))

    scheduler = entries["external_continuation"][0]
    source = scheduler.read_text()
    start = "impl OpenedPacket {\n    fn seal_grant<"
    end = "pub struct ExternalWriter {"
    if source.count(start) != 1 or source.count(end) != 1:
        raise ValueError("changed registered response writer")
    first = source.index(start)
    last = source.index(end, first)
    body = origin.joined.once(source[first:last],
        "fn seal_grant<K:Aead>(self,mut primitive:K,grant:ExternalGrant)",
        "fn seal_grant<K:Aead,G:PacketRelease>(self,mut primitive:K,grant:G)")
    for accessor in ("who", "binding", "transcript", "wire", "request", "record"):
        call = f"grant.{accessor}()"
        if call not in body:
            raise ValueError("missing sealed grant accessor " + accessor)
        body = body.replace(call, f"grant.grant().{accessor}()")
    body = origin.joined.once(body, "grant.release(self.assignment.owner", "grant.release_record(self.assignment.owner")
    scheduler.write_text(source[:first] + RELEASE.read_text() + "\n" + body + source[last:] + "\n" + PEER.read_text())

    for name in APPS:
        registry = entries[name][0].with_name("protected_enrollment.rs.in")
        anchor = "impl<'run> ReservedSource<'run>{"
        source = origin.joined.once(registry.read_text(), anchor, SOCKET.read_text() + "\n" + anchor)
        registry.write_text(origin.joined.once(source, "&&& x.source==c && x.peer.valid()",
                                               "&&& x.valid() && x.source==c && x.peer.valid()"))


CONTROLS = (
    ('unbound_certified_packet_context','confined_boundary','effects.rs','effects::measured_prelude::owned','SourceAuthorized::grant_packet',
     'if self.completed.ctx!=ctx {return (None,Ghost(self.completed.worker));}', 'if false {return (None,Ghost(self.completed.worker));}'),
    ('substitute_certified_peer_context','external_continuation','application_scheduler.rs',None,'IssuedPeer::answer_certified',
     'cert.grant_packet(p.assignment.context,t,','cert.grant_packet(0,t,'),
    ('discard_certified_written_response',APPS[0],'protected_enrollment.rs.in',None,'CertifiedSocket::answer',
     'self.peer.answer_certified(self.source.slot,primitive,self.source.auth,t)',
     'let (_,report)=self.peer.answer_certified(self.source.slot,primitive,self.source.auth,t);(None,report)'),
    ('change_certified_response_slot',APPS[1],'protected_enrollment.rs.in',None,'CertifiedSocket::answer',
     'self.peer.answer_certified(self.source.slot,primitive,self.source.auth,t)',
     'self.peer.answer_certified(self.source.ctx,primitive,self.source.auth,t)'),
)
