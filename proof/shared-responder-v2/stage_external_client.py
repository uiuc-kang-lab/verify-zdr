"""Attach the initiator-only key return to the enrolled external peer."""
from pathlib import Path

import stage_certified_socket as certified

HERE = Path(__file__).resolve().parent
SPLIT = HERE / "external_initiator_split.rs.in"
PEER = HERE / "registered_external_client.rs.in"
AGREEMENT = HERE / "registered_client_agreement.rs.in"
VECTORS = HERE / "registered_external_client_vectors.rs.in"
EXPECTED = "Registered client split and ticket matched at seven enrollment and handshake cuts"
INPUTS = (Path(__file__), SPLIT, PEER, AGREEMENT, VECTORS)
CONTROLS = (
    ("reverse_agreement_at_measured_worker", "confined_boundary", "noise_nk.rs", "noise_nk", "registered_split_agrees",
     "ensures rx==server.receive_key(),tx==server.send_key(),", "ensures rx==server.send_key(),tx==server.receive_key(),"),
    ("exchange_registered_initiator_directions", "confined_boundary", "noise_nk.rs", "noise_nk", "finish_external_initiator",
     "Some((channel,rx,tx))", "Some((channel,tx,rx))"),
    ("accept_different_registered_attempt", "confined_boundary", "effects.rs", "effects::measured_prelude::owned", "begin_external",
     " || seat.label.attempt!=peer.peer.label.attempt", ""),
    ("complete_registered_client_in_wrong_context", "confined_boundary", "effects.rs", "effects::measured_prelude::owned", "ExternalInitiator::complete",
     "ctx!=self.ctx || ", ""),
    ("complete_registered_client_on_another_first", "confined_boundary", "effects.rs", "effects::measured_prelude::owned", "ExternalInitiator::complete",
     " || !crate::policy::same_bytes(&p.first,first)", ""),
)


def attach(entries):
    root = entries["confined_boundary"][0]
    certified.add(root.with_name("noise_nk.rs"), "pub struct Responder<P:Primitives>", SPLIT.read_text())
    certified.add(root.with_name("noise_nk.rs"), "/// The compatibility handshake API", AGREEMENT.read_text())
    path = root.with_name("effects.rs")
    certified.add(path, "pub open spec fn assigned_packet<", PEER.read_text())
    noise = root.with_name("noise_nk.rs")
    text = noise.read_text()
    anchor = "i.first()==final(first)@\n      && write_relation"
    noise.write_text(certified.joined.once(text, anchor, anchor.replace("&& write_relation", "&& i.ephemeral().len()==32 && write_relation")))
    anchor = "&& i.flight()==final(first)@ && i.valid(),None=>true}"
    path.write_text(certified.joined.once(path.read_text(), anchor, anchor.replace("i.valid()", "i.generated()")))
    # Bind the peer to the same invariant roster lifetime as the issued seat.
    text = path.read_text()
    start = text.index("    pub fn allocate<S:server::Primitives,")
    contract = text[start:text.index("    {", start)]
    wrapped = contract.replace("fn allocate<", "fn allocate_external<").replace("Peer<K>)", "SourcePeer<'run,K>)")
    text = text[:start] + wrapped + """    {
        let (queued,peer)=self.allocate(owner,epoch,k,handler,challenge)?;
        Some((queued,SourcePeer{peer,brand:core::marker::PhantomData}))
    }
""" + text[start:]
    # The existing authenticated seal, byte bounds, and ticket construction are
    # shared verbatim. The original length test still precedes the Noise finish.
    start = text.index("    let mut peer=nk::finish_initiator(p.init,&second)?;")
    end = text.index("\n}", start)
    body = text[text.index("    let mut plain=", start):end]
    if body.count("composition::send_request(") != 1 or "label:p.label" not in body:
        raise ValueError("different original ticket construction")
    text = text[:start] + """    let peer=nk::finish_initiator(p.init,&second)?;
    mint_registered(p.label,p.session,p.first,second,peer,p.request,id,body)""" + text[end:]
    b = body.replace("p.request","request").replace("label:p.label,session:p.session,first:p.first,", "label,session,first,")
    header = """fn mint_registered<C:nk::Primitives>(label:Label,session:Session,first:[u8;48],second:[u8;48],
    mut peer:nk::Channel<C>,request:u32,id:[u8;8],body:&[u8])->(v:Option<Ticket<C>>)
    requires request<=61440,body.len()<=request as usize,
        peer.session()==session,peer.endpoint()==Endpoint::Client,peer.transcript()==seq![first@,second@],peer.sent().len()==0,
    ensures v matches Some(t) ==> t.minted() && t.owner_id()==id@ && t.who()==label && t.link()==(session,seq![first@,second@])
        && t.issued_by@==peer && records::request_valid(t.submitted(),request as usize)
        && t.submitted().subrange(1,9)==id@ && t.submitted().skip(9)==body@
        && t.local().session()==t.link().0 && t.local().transcript()==t.link().1 && t.local().endpoint()==Endpoint::Client
        && t.local().sent()==seq![t.submitted()] && t.sealed().len()==25+body.len(),
{
"""
    text = certified.joined.once(text, "pub struct Ready<C:", header + b + "\n}\n\npub struct Ready<C:")
    path.write_text(text)
    for name in certified.joined.APPS:
        path = entries[name][0].with_name("protected_enrollment.rs.in")
        text = path.read_text()
        start = text.index("    fn allocate(&mut self,owner:usize,epoch:measured::Epoch<S>")
        end = text.index("\n", text.index("{self.source.allocate(", start))
        method = text[start:end]
        new = method.replace("allocate(", "allocate_external(").replace("owned::Peer<K>", "owned::SourcePeer<'run,K>")
        path.write_text(certified.joined.once(text, method, method + "\n" + new))


def fixture(source):
    source = certified.joined.once(source, "mod predicted {", VECTORS.read_text() + "\nmod predicted {")
    anchor = "    canonical_cases(&d);"
    return certified.joined.once(source, anchor, f'    external_client_cases(&d);\n    println!("{EXPECTED}");\n' + anchor)
