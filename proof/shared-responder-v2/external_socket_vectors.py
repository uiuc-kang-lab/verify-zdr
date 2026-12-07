"""Mix an ordinary Noise client with both external routes in one issued socket dispatcher."""
import stage_external_socket as stage

parent = stage.parent
EXPECTED = "both socket dispatchers completed interleaved honest, registered and public-model receipts and rejected all 53 failed second-flight prefixes"
VECTOR = stage.HERE / "external_socket_vectors.rs.in"


def routes():
    # Import the existing measured enrollment, directional-key AEAD and selected model checks.
    old = parent.graph.fixtures()
    common = old[:old.index("// Linked to the verified entry points.")]
    common = common[:common.index("struct HashProvider;")] + common[common.index("mod enrolled {"):]
    start = old.index("fn frame(", old.index("use wire_origin::{Answer,Payload};"))
    lane = old[start:old.index("struct PortGame")]
    lane = lane.replace("struct Lane {", "pub(super) struct Lane {")
    for name in ("challenge", "offer", "first", "second"):
        lane = stage.once(lane, name + ":", "pub(super) " + name + ":")
    public = old[old.index("fn public_lane("):old.index("fn take_writer")]
    buffers = old[old.index("struct Buffers{"):old.index("fn mixed(")]
    buffers = stage.once(buffers,"ModelPeer<'_,'_,Sha256>","ModelPeer<'_,'_,super::HashModel>")
    return """
mod routes {
use confined_boundary::{offer, effects::measured_prelude::owned::ExternalGrant};
use confined_inference::scheduled_external_polls::Tape;
""" + common + lane + "pub(super) " + public + buffers + """
impl Lane {
    pub(super) fn epoch(&self,id:usize,audit:&super::Rc<super::RefCell<super::Observed>>)->super::Epoch {
        assert!(audit.borrow_mut().external.insert(id,(self.first,self.second,self.rx,self.tx)).is_none());
        super::Epoch{nonce:self.challenge,offer:self.offer[4..].to_vec(),binding:[0;32],server:None}
    }
}
pub(super) fn connection(d:super::Deployment)->(Lane,ExternalGrant,Vec<u8>){enrolled::connection(d,16392,61440)}
pub(super) fn public_reply(p:public_external::ModelPeer<'_,'_,super::HashModel>,lane:&Lane){
    check_model(p,lane,&mut Buffers::new(),&[false,false,true]);
}
pub(super) fn registered_reply(p:external_continuation::IssuedPeer,g:ExternalGrant,r:&[u8]){enrolled::check(p,g,r,true);}
}
"""


def fixture():
    src = parent.vectors.fixture()
    src = stage.once(src, "struct Observed {", """struct Observed {
    external:std::collections::BTreeMap<usize,([u8;48],[u8;48],u8,u8)>,""")
    src = stage.once(src, "let first:[u8;48]=[k,t].concat().try_into().unwrap();", """let first:[u8;48]=[k,t].concat().try_into().unwrap();
                if let Some((expected,f,rx,tx))=self.audit.borrow_mut().external.remove(&ctx){
                    assert_eq!(first,expected);
                    return Some(Reply::Second(Packet{point:f[..32].try_into().unwrap(),tag:f[32..].to_vec(),frame:frame(&f)},
                        Status::Leak([rx;32],[tx;32])));
                }""")
    body = VECTOR.read_text()
    src = stage.once(src,"mod predicted {",routes()+body.replace("APP_CRATE","owned_application").replace(" PREDICTION","")+"\nmod predicted {")
    src = stage.once(src,"use committed_application::socket_prediction::Prediction;", "use committed_application::socket_prediction::Prediction;\n"
                     + body.replace("APP_CRATE","committed_application").replace(" PREDICTION",", Prediction {request_body:3,response_body:3}"))
    call = "    pair(&d, &model, false);"
    return stage.once(src,call,'    mixed_external(&d,&model);\n    predicted::mixed_external(&d,&model);\n    println!("'+EXPECTED+'");\n'+call)
