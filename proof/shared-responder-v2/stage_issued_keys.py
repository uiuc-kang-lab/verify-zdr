"""Carry the Noise witnesses through the real dispatcher and measured session."""
import json

from check_retained_wire import HERE, base, once, source_tree, stage as retained
from stage_retained_wire import section

PARENT = HERE / "retained-wire-evidence.json"


def stage(work):
    if base.sha(PARENT) != "63b68ae86e86f2d444c6507b745b970f1d85cc90a9133d46bf0e19e0d8c0759c":
        raise ValueError("different retained-channel predecessor")
    effects, _ = retained(work)
    if source_tree(work/"src") != json.loads(PARENT.read_bytes())["staged_boundary_sha256"]:
        raise ValueError("retained-channel verification source changed")
    noise = work/"src/noise_nk.rs"
    s = noise.read_text()
    s = once(s,"/// The compatibility handshake API",(HERE/"issued_split.rs.in").read_text()+"\n/// The compatibility handshake API")
    s = once(s,"!c.receive_used() && !c.send_used() }",
             "!c.receive_used() && !c.send_used() && (c.endpoint()!=Endpoint::Server || issued_split(c)) }")
    s = once(s,"Stage::NewResponder(r) => if self.endpoint","Stage::NewResponder(r) => if initialized_responder(r) && self.endpoint")
    s = section(s,"pub fn finish_responder","pub open spec fn initialized_responder",[
        ("        read_relation::<P>","        ephemeral.len()==32 && read_relation::<P>")])
    s = section(s,"Stage::NewResponder(r)=>{","self.state=Stage::PendingResponder(c,second)",[
        ("                      read_relation::<P>","                      ephemeral.len()==32 && read_relation::<P>"),
        ("                    assert(prior.accepts", """                    assert(derived_server_keys(c,r.private(),ck1,h1,e,ck2,h2));
                    assert(issued_split(c));
                    assert(prior.accepts""")])
    noise.write_text(s)

    server = work/"src/server.rs"
    server.write_text(once(server.read_text(),"    ensures started.session().key@==encoded.subrange(4,36),","""    ensures offer::valid(encoded), started.session().key@==encoded.subrange(4,36),
        encoded.subrange(36,68)==deployment@[0]@, encoded.subrange(68,100)==deployment@[1]@,
        encoded.subrange(100,132)==deployment@[2]@, encoded.subrange(132,164)==deployment@[3]@,
        offer::word(encoded,164)==request, offer::word(encoded,168)==response,
        deployment@[3]==P::digest(preimage::configuration_input(request,response)),"""))
    s = section(effects.read_text(),"pub open spec fn server_handshake_origin","pub open spec fn final_input_path",[
        ("        && transport.session()", "        && P::Handshake::unused_transport(transport) && transport.session()")])
    s = once(s,"pub struct Used<C:",(HERE/"issued_record.rs.in").read_text()+"\npub struct Used<C:")
    s = once(s,"            &&& established::<P>(u.channel", """            &&& issued_record::<P,C>(u.channel,u.offer,u.second,u.input.skip(old(io).received().len() as int),epoch.release(),caps.0,caps.1)
            &&& established::<P>(u.channel""")
    s = once(s,"    let end=exchange::<I,P,C,L>", """    proof {identify_issued_record::<P,C>(sealed.state(),offer,second,
        input.skip(old(io).received().len() as int),epoch.release(),q,r);}
    let end=exchange::<I,P,C,L>""")
    effects.write_text(s)
    return effects
