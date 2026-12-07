//! Compare the two independently typed application dispatchers at publication
//! and private return. The length and status comparisons here are ghost data.
use crate::{Order, Published, PrivateResult, Checkpoint, selected_producer as selected};
use crate::socket_prediction::{Role, dummy};
use owned_application as source;
use confined_boundary::{client, effects, offer, noise_nk};
use confined_inference::decoder;
use wire_origin::Payload;
use vstd::prelude::*;

verus! {
pub proof fn request_at_publication(left: source::Order, right: Order)
    requires left.valid(), right.valid(),
    ensures ({
        let original = left.cut().last().1->Request_0@;
        let predicted = right.cut().last().1->Request_0@;
        &&& left.cut().last().1 is Request && right.cut().last().1 is Request
        &&& predicted == right.request_packet()
        &&& (predicted == dummy(Role::Request, original.len()))
            == (right.prediction().size(Role::Request,right.ep().request) == left.request().len())
        &&& (predicted == dummy(Role::Request, original.len()))
            == (left.ciphertext().len() == right.ciphertext().len())
    }),
{}

pub proof fn response_at_publication<H: source::Checkpoint, K: Checkpoint>(
    left: source::Order, lp: source::Published<H>, lg: wire_origin::Log,
    right: Order, rp: Published<K>, rg: wire_origin::Log,
)
    requires lp.valid(left,lg), rp.valid(right,rg),
    ensures ({
        let original = lp.cut().last().1->Response_0@;
        let predicted = rp.cut().last().1->Response_0@;
        &&& lp.cut().last().1 is Response && rp.cut().last().1 is Response
        &&& predicted == right.response_packet()
        &&& (predicted == dummy(Role::Response, original.len()))
            == (right.prediction().size(Role::Response,right.ep().response) == lp.produced().bytes().len())
        &&& (predicted == dummy(Role::Response, original.len()))
            == (lp.ciphertext().len() == rp.ciphertext().len())
    }),
{}

/// Number of initial network-order length bytes shared by the two frames.
pub open spec fn shared_header(a: u32, b: u32) -> int {
    let x=offer::word_bytes(a);
    let y=offer::word_bytes(b);
    if x[0]!=y[0] {0} else if x[1]!=y[1] {1} else if x[2]!=y[2] {2}
    else if x[3]!=y[3] {3} else {4}
}

proof fn frame_prefix(a: Seq<u8>, b: Seq<u8>, end: int)
    requires a.len()<=u32::MAX, b.len()<=u32::MAX, 0<=end<=4,
    ensures ({
        let n=shared_header(a.len() as u32,b.len() as u32);
        &&& (effects::frame(a).take(end)==effects::frame(b).take(end)) == (end<=n)
        &&& (n==4) == (a.len()==b.len())
    }),
{
    let x=a.len() as u32; let y=b.len() as u32;
    let hx=offer::word_bytes(x); let hy=offer::word_bytes(y);
    let n=shared_header(x,y);
    if n==4 {
        assert(x==y) by(bit_vector)
            requires (x>>24) as u8==(y>>24) as u8, (x>>16) as u8==(y>>16) as u8,
                (x>>8) as u8==(y>>8) as u8, x as u8==y as u8;
    }
    if end<=n {
        assert forall|i:int| 0<=i<end implies
            #[trigger] effects::frame(a).take(end)[i]==effects::frame(b).take(end)[i] by {
            assert(i==0 || i==1 || i==2 || i==3);
            assert(hx[i]==hy[i]);
        }
        assert(effects::frame(a).take(end) =~= effects::frame(b).take(end));
    } else {
        assert(hx[n]!=hy[n]);
        assert(effects::frame(a).take(end)[n]!=effects::frame(b).take(end)[n]);
    }
}

/// Applies to the actual two response writers, including the cut before any
/// bytes transfer. A host seeing the complete write argument can use end=4.
pub proof fn response_header<C:client::Primitives,H:source::Checkpoint,K:Checkpoint>(
    left:&source::Work<H>, right:&crate::Work<K>, end:int,
)
    requires left.valid::<C>(),right.valid::<C>(),left.response().is_some(),right.response().is_some(),0<=end<=4,
    ensures ({
        let l=left.response().unwrap(); let r=right.response().unwrap(); let o=right.order();
        let common=shared_header(l.ciphertext().len() as u32,r.ciphertext().len() as u32);
        &&& (left.response_write().unwrap().wire().take(end)==right.response_write().unwrap().wire().take(end))==(end<=common)
        &&& (common==4)==(o.prediction().size(Role::Response,o.ep().response)==l.produced().bytes().len())
    }),
{
    let l=left.response().unwrap(); let r=right.response().unwrap();
    response_at_publication(left.order(),l,left.grant().unwrap(),right.order(),r,right.grant().unwrap());
    frame_prefix(l.ciphertext(),r.ciphertext(),end);
}

/// The issued reply interface checks lengths and framing. These two additional
/// premises identify its reached ciphertexts with the actual paired Noise seal.
pub proof fn response_wire<N:noise_nk::Primitives,C:client::Primitives,H:source::Checkpoint,K:Checkpoint>(
    left:source::Order,l:source::Published<H>,lg:wire_origin::Log,
    right:Order,r:Published<K>,rg:wire_origin::Log,key:Seq<u8>,
)
    requires l.valid(left,lg),r.valid(right,rg),
        l.ciphertext()==N::seal_model(key,0,Seq::empty(),dummy(Role::Response,l.cut().last().1->Response_0@.len())),
        r.ciphertext()==N::seal_model(key,0,Seq::empty(),r.cut().last().1->Response_0@),
    ensures ({
        let matches_size=right.prediction().size(Role::Response,right.ep().response)==l.produced().bytes().len();
        &&& (effects::frame(l.ciphertext())==effects::frame(r.ciphertext()))==matches_size
        &&& (matches_size ==> C::digest(l.ciphertext())==C::digest(r.ciphertext()))
    }),
{
    response_at_publication(left,l,lg,right,r,rg);
    let original=l.cut().last().1->Response_0@;
    let submitted=r.cut().last().1->Response_0@;
    if right.prediction().size(Role::Response,right.ep().response)==l.produced().bytes().len() {
        assert(dummy(Role::Response,original.len())==submitted);
        assert(l.ciphertext()==r.ciphertext());
    } else {
        assert(l.ciphertext().len()!=r.ciphertext().len());
        assert(effects::frame(l.ciphertext()).len()==4+l.ciphertext().len());
        assert(effects::frame(r.ciphertext()).len()==4+r.ciphertext().len());
    }
}

pub proof fn request_wire<N:noise_nk::Primitives>(left:source::Order,right:Order,key:Seq<u8>)
    requires left.valid(),right.valid(),
        left.ciphertext()==N::seal_model(key,0,Seq::empty(),dummy(Role::Request,left.cut().last().1->Request_0@.len())),
        right.ciphertext()==N::seal_model(key,0,Seq::empty(),right.cut().last().1->Request_0@),
    ensures (effects::frame(left.ciphertext())==effects::frame(right.ciphertext()))
        == (right.prediction().size(Role::Request,right.ep().request)==left.request().len()),
{
    request_at_publication(left,right);
    if right.prediction().size(Role::Request,right.ep().request)==left.request().len() {
        assert(right.cut().last().1->Request_0@==dummy(Role::Request,left.cut().last().1->Request_0@.len()));
        assert(left.ciphertext()==right.ciphertext());
    } else {
        assert(left.ciphertext().len()!=right.ciphertext().len());
        assert(effects::frame(left.ciphertext()).len()==4+left.ciphertext().len());
        assert(effects::frame(right.ciphertext()).len()==4+right.ciphertext().len());
    }
}

/// The two receipt-gated, addressed callbacks contain the same private bytes
/// even when a prediction was wrong, provided both calls returned with the
/// same model status, private submission, checkpoint bytes, shape and cap.
pub proof fn private_return<C: client::Primitives, F:FnMut()->bool, G:FnMut()->bool>(
    left: &source::PrivateResult<source::selected_producer::Selected<'_,C,F>>,
    right: &PrivateResult<selected::Selected<'_,C,G>>,
)
    requires left.valid::<C>(), right.valid::<C>(),
        left.order().home()==right.order().home(), left.order().request()==right.order().request(),
        left.order().ep().response==right.order().ep().response,
        left.response().produced().before().bytes()==right.response().produced().before().bytes(),
        left.response().produced().before().shape()==right.response().produced().before().shape(),
        left.response().produced().bytes()[9]==right.response().produced().bytes()[9],
    ensures (left.order().home(), left.response().produced().bytes())
        == (right.order().home(), right.response().produced().bytes()),
{
    source::selected_producer::delivered::<C,F>(left);
    selected::delivered::<C,G>(right);
    let l=left.response().produced();
    let r=right.response().produced();
    confined_producer::response_independent_of_history(decoder::bf16_weights(l.before().bytes()),
        l.before().shape(),left.order().request(),l.output(),l.completion(),l.bytes(),
        r.output(),r.completion(),r.bytes(),left.order().ep().response as usize);
}
}
