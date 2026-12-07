verus! {
// Fields in the order of the CryptoVerif handshake correspondence. In this
// profile both Noise payloads are empty; each encrypted payload is a 16-byte tag.
pub struct NkFields {
    pub pk:Seq<u8>, pub prologue:Seq<u8>,
    pub ei:Seq<u8>, pub p1:Seq<u8>, pub tag1:Seq<u8>,
    pub er:Seq<u8>, pub p2:Seq<u8>, pub tag2:Seq<u8>,
    pub request_key:Seq<u8>, pub response_key:Seq<u8>,
}
pub open spec fn nk_fields(session:Session,first:Seq<u8>,second:Seq<u8>,
    request_key:Seq<u8>,response_key:Seq<u8>) -> NkFields {
    NkFields{pk:session.key@,prologue:session.binding@,
        ei:first.take(32),p1:Seq::empty(),tag1:first.skip(32),
        er:second.take(32),p2:Seq::empty(),tag2:second.skip(32),request_key,response_key}
}
pub open spec fn initiator_fields<I:Io,P:Primitives>(c:&ClientPeer<I,P>) -> NkFields {
    let w=c.witness(); let channel=c.channel().transport();
    nk_fields(w.session(),w.flights()[0],w.flights()[1],channel.send_key(),channel.receive_key())
}
pub open spec fn prepared_fields<P:Primitives>(a:Issue,first:Seq<u8>,second:Seq<u8>,
    ready:issued::Ready<P>) -> NkFields {
    nk_fields(a.session,first,second,ready.transport().receive_key(),ready.transport().send_key())
}

pub open spec fn binding_pre<C:client::Primitives>(nonce:[u8;32],key:[u8;32],d:&[[u8;32];4])->Seq<u8>{
    crate::preimage::binding_input(&nonce,&key,&C::digest(crate::preimage::deployment_input(d)))
}
pub open spec fn collision<C:client::Primitives>(x:Seq<u8>,y:Seq<u8>)->bool {
    x != y && C::digest(x)==C::digest(y)
}

// The equality premise is supplied by the computational correspondence on
// an event-faithful reduction. Neither endpoint's wire is assumed forwarded.
pub proof fn matched_handshake<I:Io,P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,
    C:client::Primitives<Handshake=Handshake<P>>>(c:&ClientPeer<I,P>,expected:policy::Policy,
    a:Issue,fields:&[[u8;32];4],first:Seq<u8>,second:Seq<u8>,r:issued::Ready<P>)
    requires c.valid(),issued_for::<P,S>(a,fields), first.len()==48, second.len()==48,
        r.transport().session()==a.session && r.transport().transcript()==seq![first,second],
        c.witness().session().binding==C::digest(binding_pre::<C>(c.witness().nonce(),c.witness().session().key,expected.deployment)),
        forall|b:Seq<u8>| C::digest(b)==#[trigger] S::digest(b),
        initiator_fields(c)==prepared_fields(a,first,second,r),
    ensures ({
        let w=c.witness(); let client=c.channel().transport(); let server=r.transport();
        &&& w.session()==a.session && w.flights()==server.transcript() && w.flights()==client.transcript()
        &&& client.send_key()==server.receive_key() && client.receive_key()==server.send_key()
        &&& S::issued(a.offer.skip(176),w.session().binding)
        &&& ((w.nonce()==a.nonce && expected.deployment==fields)
            || collision::<C>(binding_pre::<C>(w.nonce(),w.session().key,expected.deployment),
                            binding_pre::<C>(a.nonce,a.session.key,fields))
            || collision::<C>(crate::preimage::deployment_input(expected.deployment),
                            crate::preimage::deployment_input(fields)))
    }),
{
    let w=c.witness();
    assert(w.session().key =~= a.session.key);
    assert(w.session().binding =~= a.session.binding);
    assert(first.take(32)+first.skip(32) =~= first);
    assert(second.take(32)+second.skip(32) =~= second);
    assert(w.flights()[0].take(32)+w.flights()[0].skip(32) =~= w.flights()[0]);
    assert(w.flights()[1].take(32)+w.flights()[1].skip(32) =~= w.flights()[1]);
    assert(w.flights() =~= seq![first,second]);
    let dc=crate::preimage::deployment_input(expected.deployment);
    let ds=crate::preimage::deployment_input(fields);
    assert(C::digest(ds)==S::digest(ds));
    let bc=binding_pre::<C>(w.nonce(),w.session().key,expected.deployment);
    let bs=binding_pre::<C>(a.nonce,a.session.key,fields);
    assert(C::digest(bs)==S::digest(bs));
    if bc==bs {
        assert(bc.subrange(65,97) =~= w.nonce()@);
        assert(bs.subrange(65,97) =~= a.nonce@);
        assert(w.nonce() =~= a.nonce);
        assert(bc.skip(129) =~= C::digest(dc)@);
        assert(bs.skip(129) =~= C::digest(ds)@);
        assert(C::digest(dc) =~= C::digest(ds));
        if dc==ds {
            assert forall|i:int| 0<=i<4 implies #[trigger] expected.deployment@[i]==fields@[i] by {
                if i==0 {} else if i==1 {} else if i==2 {} else {assert(i==3);}
                assert(dc.subrange(31+32*i,63+32*i) =~= expected.deployment@[i]@);
                assert(ds.subrange(31+32*i,63+32*i) =~= fields@[i]@);
                assert(expected.deployment@[i] =~= fields@[i]);
            }
            assert(expected.deployment@ =~= fields@);
        }
    }
}
}

verus! {
// Recover the identical fixed offer metadata even when the signed evidence
// has another encoding or issuance time.
pub proof fn offer_metadata<I:Io,P:Primitives,S:server::Primitives<Handshake=Handshake<P>>,
    C:client::Primitives<Handshake=Handshake<P>>>(c:&ClientPeer<I,P>,expected:policy::Policy,a:Issue)
    requires c.valid(),issued_for::<P,S>(a,expected.deployment),
        client::approval_matches::<C>(expected,c.witness().document(),&c.witness().nonce(),c.channel().approval()),
        c.witness().session()==a.session,
        c.witness().session().key@==c.witness().document().subrange(4,36),
    ensures a.offer.take(172)==c.witness().document().take(172),
        C::authenticated(c.witness().document().skip(176),c.channel().approval().claims),
        S::issued(a.offer.skip(176),a.session.binding),
        (a.offer==c.witness().document()) == (a.offer.skip(176)==c.witness().document().skip(176)),
{
    let b=c.witness().document();let d=c.channel().approval().deployment;
    assert(d@ =~= expected.deployment@);
    assert(b.skip(176) =~= b.subrange(176,b.len() as int));
    assert(b.take(4) =~= a.offer.take(4));
    equal_word(b,a.offer,164,16392);
    equal_word(b,a.offer,168,61440);
    assert forall|i:int| 0<=i<172 implies b[i]==#[trigger] a.offer[i] by {
        let j=if i<4 {0int} else if i<36 {4} else if i<68 {36} else if i<100 {68}
            else if i<132 {100} else if i<164 {132} else if i<168 {164} else {168};
        let n=if j==0 || j>=164 {4int} else {32int};
        assert(b.subrange(j,j+n)==a.offer.subrange(j,j+n));
        assert(b.subrange(j,j+n)[i-j]==b[i] && a.offer.subrange(j,j+n)[i-j]==a.offer[i]);
    }
    assert(b.take(172) =~= a.offer.take(172));
    if b.skip(176)==a.offer.skip(176) {
        assert(b.skip(176).len()==b.len()-176);
        assert(a.offer.skip(176).len()==a.offer.len()-176);
        assert(offer::word(a.offer,172)==offer::word(b,172));
        let n=offer::word(b,172);
        assert(0<=n<=u32::MAX);
        equal_word(b,a.offer,172,n as u32);
        assert(b.take(172)+b.subrange(172,176)+b.skip(176) =~= b);
        assert(a.offer.take(172)+a.offer.subrange(172,176)+a.offer.skip(176) =~= a.offer);
    }
}

proof fn equal_word(a:Seq<u8>,b:Seq<u8>,i:int,n:u32)
    requires 0<=i, i+4<=a.len(), i+4<=b.len(), offer::word(a,i)==n,offer::word(b,i)==n,
    ensures a.subrange(i,i+4)==b.subrange(i,i+4),
{
    offer::canonical_word(a.subrange(i,i+4),n);
    offer::canonical_word(b.subrange(i,i+4),n);
}
}
