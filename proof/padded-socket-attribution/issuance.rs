// Ghost observations of the extracted worker, including its ordinary failure returns.
verus! {
pub struct Issue {
    pub nonce:[u8;32], pub session:Session, pub offer:Seq<u8>,
}
pub enum IssueCut {
    Before, Offered(Issue), Reply(Issue,Seq<u8>,Seq<u8>),
}
pub open spec fn issued_for<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>>(
    a:Issue, d:&[[u8;32];4]) -> bool {
    &&& crate::offer::valid(a.offer) && a.offer.len() <= 16560
    &&& crate::offer::word(a.offer,164)==16392 && crate::offer::word(a.offer,168)==61440
    &&& a.session.key@ == a.offer.subrange(4,36)
    &&& a.session.binding == S::digest(crate::preimage::binding_input(&a.nonce,&a.session.key,
            &S::digest(crate::preimage::deployment_input(d))))
    &&& S::issued(a.offer.skip(176),a.session.binding)
    &&& a.offer.subrange(36,68)==d@[0]@ && a.offer.subrange(68,100)==d@[1]@
    &&& a.offer.subrange(100,132)==d@[2]@ && a.offer.subrange(132,164)==d@[3]@
}
pub fn observe_start<I:Io,P:Primitives,S:server::Primitives<Handshake=Handshake<P>>>(
    io:&mut I,primitives:&mut S,deployment:&[[u8;32];4],cut:&mut Ghost<IssueCut>,
    prepared:&mut Ghost<Option<issued::Ready<P>>>)
    -> (result:Option<issued::Ready<P>>)
    ensures (result matches Some(r) ==> final(prepared)@==Some(r)),
        cut_bytes::<P,S>(final(cut)@,deployment,old(io).received(),final(io).received(),old(io).observed(),final(io).observed()),
        match final(cut)@ {
        IssueCut::Before => final(prepared)@.is_none() && result.is_none() && final(io).observed()==old(io).observed(),
        IssueCut::Offered(a) => final(prepared)@.is_none() && result.is_none() && issued_for::<P,S>(a,deployment)
            && effects::extension(old(io).observed(),final(io).observed(),effects::frame(a.offer)),
        IssueCut::Reply(a,first,second) => {
            &&& final(prepared)@ matches Some(r) && r.transport().session()==a.session
                && r.transport().transcript()==seq![first,second]
            &&& issued_for::<P,S>(a,deployment) && first.len()==48 && second.len()==48
            &&& final(io).received()==old(io).received()+effects::frame(a.nonce@)+effects::frame(first)
            &&& effects::extension(old(io).observed()+effects::frame(a.offer),final(io).observed(),effects::frame(second))
            &&& result matches Some(r) ==> r.transport().session()==a.session
                && r.transport().transcript()==seq![first,second]
                && final(io).observed()==old(io).observed()+effects::frame(a.offer)+effects::frame(second)
        },
    },
{
    proof { *cut=Ghost(IssueCut::Before); *prepared=Ghost(None); }
    let(q,r)=(16392u32,61440u32);let max_offer=16560usize;
    // OBSERVED_START
    Some(ready)
}
}
verus! {
proof fn header_value(n:u32)
    ensures crate::offer::word(crate::offer::word_bytes(n),0)==n,
{
    assert(((n >> 24) as u8) as u32 * 16777216u32 + ((n >> 16) as u8) as u32 * 65536u32
        + ((n >> 8) as u8) as u32 * 256 + (n as u8) as u32==n) by(bit_vector);
}

// A complete frame read cannot consume part of a different length-prefixed frame.
proof fn split_frame(a:Seq<u8>, b:Seq<u8>, x:Seq<u8>, y:Seq<u8>)
    requires a.len()<=u32::MAX, b.len()<=u32::MAX,
        effects::prefix(effects::frame(a)+x,effects::frame(b)+y),
    ensures a==b, effects::prefix(x,y),
{
    let l=effects::frame(a)+x;
    let r=effects::frame(b)+y;
    assert(l.take(4) =~= crate::offer::word_bytes(a.len() as u32));
    assert(r.take(4) =~= crate::offer::word_bytes(b.len() as u32));
    assert(l.take(4) =~= r.take(4));
    header_value(a.len() as u32); header_value(b.len() as u32);
    assert(a.len()==b.len());
    assert forall|i:int| 0<=i<a.len() implies #[trigger] a[i]==b[i] by {
        assert(a[i]==l[4+i]); assert(b[i]==r[4+i]); assert(l[4+i]==r.take(l.len() as int)[4+i]);
    }
    assert(a =~= b);
    assert forall|i:int| 0<=i<x.len() implies #[trigger] x[i]==y[i] by {
        let j=4+a.len()+i;
        assert(x[i]==l[j]); assert(y[i]==r[j]); assert(l[j]==r.take(l.len() as int)[j]);
    }
    assert(y.take(x.len() as int) =~= x);
}

proof fn cancel(base:Seq<u8>,x:Seq<u8>,y:Seq<u8>)
    requires base+x==base+y, ensures x==y,
{
    assert((base+x).skip(base.len() as int) =~= x);
    assert((base+y).skip(base.len() as int) =~= y);
}

pub open spec fn cut_bytes<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>>(
    cut:IssueCut, deployment:&[[u8;32];4], prior_in:Seq<u8>, ins:Seq<u8>,
    prior_out:Seq<u8>, outs:Seq<u8>) -> bool {
    match cut {
        IssueCut::Before => outs==prior_out,
        IssueCut::Offered(a) => issued_for::<P,S>(a,deployment)
            && effects::extension(prior_out,outs,effects::frame(a.offer)),
        IssueCut::Reply(a,f,s) => issued_for::<P,S>(a,deployment) && f.len()==48 && s.len()==48
            && ins==prior_in+effects::frame(a.nonce@)+effects::frame(f)
            && effects::extension(prior_out+effects::frame(a.offer),outs,effects::frame(s)),
    }
}

// The two stream-prefix premises describe the actual bytes on the selected
// legs. No successful service return or preselected equal transcript is assumed.
pub proof fn connected_origin<P:Primitives,S:server::Primitives<Handshake=Handshake<P>>>(
    w:Witness, cut:IssueCut, deployment:&[[u8;32];4], pi:Seq<u8>, po:Seq<u8>,
    consumed:Seq<u8>, emitted:Seq<u8>)
    requires w.document().len()<=16560,
        cut_bytes::<P,S>(cut,deployment,pi,pi+consumed,po,po+emitted),
        effects::prefix(effects::frame(w.document())+effects::frame(w.flights()[1]),emitted),
        effects::prefix(consumed,effects::frame(w.nonce()@)+effects::frame(w.flights()[0])),
    ensures match cut {
        IssueCut::Reply(a,f,s) => a.offer==w.document() && a.nonce==w.nonce()
            && seq![f,s]==w.flights() && issued_for::<P,S>(a,deployment)
            && emitted==effects::frame(a.offer)+effects::frame(s),
        _=>false,
    },
{
    let first=w.flights()[0];let second=w.flights()[1];
    assert(first.len()==48 && second.len()==48);
    let client_in=effects::frame(w.document())+effects::frame(second);
    match cut {
        IssueCut::Before=>{},
        IssueCut::Offered(a)=>{
            let offer=effects::frame(a.offer);
            let k=choose|k:int| 0<=k<=offer.len() && po+emitted==po+offer.take(k);
            cancel(po,emitted,offer.take(k));
            assert(effects::prefix(client_in,offer+Seq::empty())) by {
                assert((offer+Seq::empty()).take(client_in.len() as int) =~= client_in);
            }
            split_frame(w.document(),a.offer,effects::frame(second),Seq::empty());
        },
        IssueCut::Reply(a,f,s)=>{
            let offer=effects::frame(a.offer);let reply=effects::frame(s);
            let k=choose|k:int| 0<=k<=reply.len() && po+emitted==(po+offer)+reply.take(k);
            assert((po+offer)+reply.take(k) =~= po+(offer+reply.take(k)));
            cancel(po,emitted,offer+reply.take(k));
            split_frame(w.document(),a.offer,effects::frame(second),reply.take(k));
            assert(k==reply.len());
            assert(reply.take(k) =~= reply);
            assert(effects::frame(second)+Seq::empty() =~= effects::frame(second));
            assert(effects::frame(s)+Seq::empty() =~= effects::frame(s));
            split_frame(second,s,Seq::empty(),Seq::empty());
            assert((pi+effects::frame(a.nonce@))+effects::frame(f) =~= pi+(effects::frame(a.nonce@)+effects::frame(f)));
            cancel(pi,consumed,effects::frame(a.nonce@)+effects::frame(f));
            split_frame(a.nonce@,w.nonce()@,effects::frame(f),effects::frame(first));
            assert(a.nonce =~= w.nonce());
            assert(effects::frame(f)+Seq::empty() =~= effects::frame(f));
            assert(effects::frame(first)+Seq::empty() =~= effects::frame(first));
            split_frame(f,first,Seq::empty(),Seq::empty());
            assert(seq![f,s] =~= w.flights());
        },
    }
}
}

verus! {
pub proof fn approved_origin<I:Io,P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,
    C:client::Primitives<Handshake=Handshake<P>>>(client:&ClientPeer<I,P>, expected:policy::Policy,
    deployment:&[[u8;32];4], cut:IssueCut, pi:Seq<u8>,po:Seq<u8>,consumed:Seq<u8>,emitted:Seq<u8>)
    requires ({
        let w=client.witness();
        &&& client::approval_matches::<C>(expected,w.document(),&w.nonce(),client.channel().approval())
        &&& w.document().len()<=16560 && w.session().key@==w.document().subrange(4,36)
        &&& w.session().binding==C::digest(crate::preimage::binding_input(&w.nonce(),&w.session().key,
            &C::digest(crate::preimage::deployment_input(expected.deployment))))
        &&& cut_bytes::<P,S>(cut,deployment,pi,pi+consumed,po,po+emitted)
        &&& effects::prefix(effects::frame(w.document())+effects::frame(w.flights()[1]),emitted)
        &&& effects::prefix(consumed,effects::frame(w.nonce()@)+effects::frame(w.flights()[0]))
    }), forall|b:Seq<u8>| C::digest(b)==#[trigger] S::digest(b),
    ensures match cut {
        IssueCut::Reply(a,f,s)=>a.session==client.witness().session() && a.nonce==client.witness().nonce()
            && deployment==expected.deployment && a.offer==client.witness().document()
            && S::issued(a.offer.skip(176),a.session.binding) && seq![f,s]==client.witness().flights(),
        _=>false,
    },
{
    let w=client.witness(); let approval=client.channel().approval();
    connected_origin::<P,S>(w,cut,deployment,pi,po,consumed,emitted);
    if let IssueCut::Reply(a,f,s)=cut {
        assert(deployment@[0] =~= approval.deployment@[0]);
        assert(deployment@[1] =~= approval.deployment@[1]);
        assert(deployment@[2] =~= approval.deployment@[2]);
        assert(deployment@[3] =~= approval.deployment@[3]);
        assert(deployment@ =~= approval.deployment@);
        assert(expected.deployment@ =~= approval.deployment@);
        assert(a.session.key =~= w.session().key);
        let input=crate::preimage::deployment_input(deployment);
        assert(C::digest(input)==S::digest(input));
        let binding=crate::preimage::binding_input(&a.nonce,&a.session.key,&S::digest(input));
        assert(C::digest(binding)==S::digest(binding));
    }
}
}
