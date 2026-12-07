//! Empty handshake payload, nonempty DH extraction input, and the subsequent split.
use super as split;
use crate::{finite as f,noise,reduction as h};
use noise::Secret;
use vstd::prelude::*;
verus! {
pub open spec fn derive(mac:h::Hmac,ck:h::Bytes,input:h::Bytes)->h::Pair {
    h::expand(h::keyed(mac,mac(ck,input)))
}
pub open spec fn real(mac:h::Hmac,input:h::Bytes,v:split::Vote)->nat {
    f::sum(split::width(),|i:nat|split::detect(v,derive(mac,split::word(i),input)))
}
pub open spec fn ask(input:h::Bytes)->h::Choose {|_:nat| |_:h::History|Some(input)}
pub open spec fn tally(mac:h::Hmac,input:h::Bytes,v:split::Vote,g:h::Game)->nat {
    h::votes(1,mac,ask(input),split::test(v),1,g)
}
pub open spec fn cost(mac:h::Hmac,input:h::Bytes,v:split::Vote)->nat {
    let t=|g:h::Game|tally(mac,input,v,g);
    h::gap(t(h::Game::ExtractReal),t(h::Game::ExtractRF))
       +h::gap(t(h::Game::ExpandReal(0)),t(h::Game::ExpandRF(0)))
}
pub open spec fn mark(mac:h::Hmac,input:h::Bytes,v:split::Vote,g:h::Game)->spec_fn(nat)->nat {
    |t:nat|h::mark(1,mac,ask(input),split::test(v),g,0,t)
}
proof fn point(mac:h::Hmac,input:h::Bytes,v:split::Vote,i:nat,j:nat,k:nat,l:nat)
    requires i<split::width(),j<split::width(),k<split::width(),l<split::width(),
    ensures mark(mac,input,v,h::Game::Real)(split::tag(i,j,k,l))==split::detect(v,derive(mac,split::word(i),input)),
        mark(mac,input,v,h::Game::Ideal)(split::tag(i,j,k,l))==split::detect(v,(split::word(k),split::word(l))),
{
    split::decode(i,j,k,l);reveal_with_fuel(h::run,2);
    let d=h::deck(1,split::tag(i,j,k,l));
    assert(h::view(mac,d,h::Game::Real,ask(input)(0),1) =~= seq![(input,derive(mac,split::word(i),input))]);
    assert(h::view(mac,d,h::Game::Ideal,ask(input)(0),1) =~= seq![(input,(split::word(k),split::word(l)))]);
}
pub proof fn bound(mac:h::Hmac,input:h::Bytes,v:split::Vote)
    requires input.len()==32,
    ensures h::gap(split::width()*split::width()*split::width()*real(mac,input,v),
                   split::width()*split::width()*split::product(v))<=cost(mac,input,v),
{
    let n=split::width();
    let honest=|i:nat|split::detect(v,derive(mac,split::word(i),input));
    let rg=|i:nat,_j:nat,_k:nat,_l:nat|honest(i);
    let ig=|_i:nat,_j:nat,k:nat,l:nat|split::detect(v,(split::word(k),split::word(l)));
    let x=mark(mac,input,v,h::Game::Real);let y=mark(mac,input,v,h::Game::Ideal);
    assert forall|i:nat,j:nat,k:nat,l:nat|i<n && j<n && k<n && l<n implies
        x(split::tag(i,j,k,l))==#[trigger] rg(i,j,k,l) by {point(mac,input,v,i,j,k,l);}
    assert forall|i:nat,j:nat,k:nat,l:nat|i<n && j<n && k<n && l<n implies
        y(split::tag(i,j,k,l))==#[trigger] ig(i,j,k,l) by {point(mac,input,v,i,j,k,l);}
    split::flatten(x,rg);split::flatten(y,ig);
    split::real_rows(rg,honest);split::ideal_rows(v,ig);
    h::complete(1,mac,ask(input),split::test(v),1);reveal_with_fuel(f::sum,2);
}

pub open spec fn flight<P:noise::Primitives>(public:h::Bytes,prior:h::Bytes,keys:h::Pair)->h::Bytes {
    public+P::seal_model(keys.1,0,P::sha(prior+public),Seq::empty())
}
pub open spec fn mac<P:noise::Primitives>()->h::Hmac {|k:h::Bytes,x:h::Bytes|noise::hmac_model::<P>(k,x)}
pub type Continue=spec_fn(h::Bytes,h::Bytes)->bool;
pub open spec fn observer<P:noise::Primitives>(public:h::Bytes,prior:h::Bytes,resume:Continue)->split::Vote {
    |p:h::Pair|resume(p.0,flight::<P>(public,prior,p))
}
pub proof fn observed<P:noise::Primitives>(input:h::Bytes,public:h::Bytes,prior:h::Bytes,resume:Continue)
    requires input.len()==32,public.len()==32,prior.len()==32,
    ensures ({
        let v=observer::<P>(public,prior,resume);let n=split::width();
        &&& h::gap(n*n*n*real(mac::<P>(),input,v),n*n*split::product(v))<=cost(mac::<P>(),input,v)
        &&& forall|p:h::Pair| #[trigger] v(p)==resume(p.0,public+P::seal_model(p.1,0,P::sha(prior+public),Seq::empty()))
    }),
{bound(mac::<P>(),input,observer::<P>(public,prior,resume));}

pub proof fn reached<P:noise::Primitives>(ck:h::Bytes,prior:h::Bytes,secret:h::Bytes,peer:h::Bytes,
    packet:h::Bytes,next:h::Bytes,end_hash:h::Bytes,input:h::Bytes)
    requires noise::write_relation::<P>(ck,prior,secret,peer,packet,next,end_hash),P::dh_model(secret,peer)==Some(input),
    ensures ({
        let pair=derive(mac::<P>(),ck,input);let pubkey=P::public_model(secret);
        &&& next==pair.0 && packet==flight::<P>(pubkey,prior,pair)
        &&& end_hash==P::sha(P::sha(prior+pubkey)+packet.subrange(32,48))
    }),
{h::source::<P>(ck,input);}
pub fn write<P:noise::Primitives>(p:&mut P,s:&mut noise::Symmetric<P::Secret>,secret:&P::Secret,
    peer:&[u8;32],packet:&mut[u8;48],Ghost(input):Ghost<h::Bytes>)->(ok:bool)
    requires input.len()==32,P::dh_model(secret.view(),peer@)==Some(input),
    ensures ok==(exists|i:int|0<=i<32 && input[i]!=0),
        ok ==> {
            let pair=derive(mac::<P>(),old(s).chaining(),input);
            &&& final(s).chaining()==pair.0 && final(packet)@==flight::<P>(P::public_model(secret.view()),old(s).transcript(),pair)
            &&& final(s).transcript()==P::sha(P::sha(old(s).transcript()+P::public_model(secret.view()))+final(packet)@.subrange(32,48))
        },
{
    let answer=noise::write_handshake(p,s,secret,peer,packet);
    proof {if answer {reached::<P>(old(s).chaining(),old(s).transcript(),secret.view(),peer@,packet@,s.chaining(),s.transcript(),input);}}
    answer
}
}

verus! {
pub open spec fn client_keys<P:noise::Primitives>(c:noise::Channel<P>,ck:h::Bytes)->bool {
    (c.send_key(),c.receive_key())==split::derive(mac::<P>(),ck)
}
pub open spec fn server_keys<P:noise::Primitives>(c:noise::Channel<P>,ck:h::Bytes)->bool {
    (c.receive_key(),c.send_key())==split::derive(mac::<P>(),ck)
}
/// Real receiving endpoint, retaining the actual second-flight authentication
/// predicate. Fixing its DH witness does not assume this packet will open.
pub fn initiator<P:noise::Primitives>(i:noise::Initiator<P>,second:&[u8],Ghost(input):Ghost<h::Bytes>)
    ->(out:Option<noise::Channel<P>>)
    requires input.len()==32,P::dh_model(i.ephemeral(),second@.take(32))==Some(input),
    ensures out matches Some(c) ==> {
        let mix=derive(mac::<P>(),i.chaining(),input);
        &&& second.len()==48 && (exists|j:int|0<=j<32 && input[j]!=0)
        &&& P::open_model(mix.1,0,P::sha(i.transcript_hash()+second@.take(32)),second@.subrange(32,48))==Some(Seq::empty())
        &&& client_keys(c,mix.0)
    },
{
    let out=noise::finish_initiator(i,second);
    proof {
        if out.is_some() {let c=out.unwrap();
            let (ck,h)=choose|ck:h::Bytes,h:h::Bytes| noise::read_relation::<P>(i.chaining(),i.transcript_hash(),
                i.ephemeral(),second@,ck,h) && c.send_key()==noise::hkdf_first::<P>(ck,Seq::empty())
                && c.receive_key()==noise::hkdf_second::<P>(ck,Seq::empty());
            h::source::<P>(i.chaining(),input);h::source::<P>(ck,Seq::empty());
        }
    }
    out
}
pub open spec fn produced<P:noise::Primitives>(r:noise::Responder<P>,first:h::Bytes,second:h::Bytes,
    c:noise::Channel<P>,ck1:h::Bytes,h1:h::Bytes,secret:h::Bytes,input:h::Bytes)->bool {
    let p=derive(mac::<P>(),ck1,input);
    &&& noise::read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),first,ck1,h1)
    &&& P::dh_model(secret,first.take(32))==Some(input) && (exists|j:int|0<=j<32 && input[j]!=0)
    &&& second==flight::<P>(P::public_model(secret),h1,p) && server_keys(c,p.0)
}
/// Both records come from the single original responder call, including its
/// read of the first flight and its empty-input transport split.
pub fn responder<P:noise::Primitives>(r:noise::Responder<P>,first:&[u8],second:&mut[u8;48])->(out:Option<noise::Channel<P>>)
    ensures out matches Some(c) ==> exists|ck1:h::Bytes,h1:h::Bytes,secret:h::Bytes,input:h::Bytes|
        #[trigger] produced::<P>(r,first@,final(second)@,c,ck1,h1,secret,input),
{
    let out=noise::finish_responder(r,first,second);
    proof {
        if out.is_some() {let c=out.unwrap();
            let (ck1,h1,e,ck2,h2)=choose|ck1:h::Bytes,h1:h::Bytes,e:h::Bytes,ck2:h::Bytes,h2:h::Bytes|
                noise::read_relation::<P>(r.chaining(),r.transcript_hash(),r.private(),first@,ck1,h1)
                && noise::write_relation::<P>(ck1,h1,e,first@.take(32),second@,ck2,h2)
                && c.send_key()==noise::hkdf_second::<P>(ck2,Seq::empty())
                && c.receive_key()==noise::hkdf_first::<P>(ck2,Seq::empty());
            let input=P::dh_model(e,first@.take(32)).unwrap();
            reached::<P>(ck1,h1,e,first@.take(32),second@,ck2,h2,input);
            h::source::<P>(ck2,Seq::empty());
            assert(produced::<P>(r,first@,second@,c,ck1,h1,e,input));
        }
    }
    out
}
}
