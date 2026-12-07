//! Exact published full-header counts at the stock sizing ceiling.
use super::{block_scores,comparison_scores,source_scores,source_rows,uniform_words,Comparison,Source,Window};
use owned_application as real;
use crate::interval_policy as ip;
use committed_application as app;
use confined_boundary::client::Primitives;
use vstd::prelude::*;

verus! {

pub open spec fn stock(socket:usize)->Window {
    Window{socket,upper:256,cap:61440,count:4}
}

pub open spec fn credit<K:app::Checkpoint>(rows:Comparison<K>,j:nat,index:nat,end:nat)->nat {
    if index<end && rows(j,index).record().cut().initial_header(){1}else{0}
}

pub proof fn matches_word(word:u16,body:u32)
    requires body<36865,
    ensures (ip::selected(256,61440,word)==body)==
        (word as nat==body as nat || word as nat==body as nat+36865),
{
    let i=word as nat;
    assert(ip::size(256,61440)==36865);
    if i<36865 {
        assert(i%36865==i);
    } else {
        vstd::arithmetic::div_mod::lemma_mod_add_multiples_vanish((i-36865) as int,36865);
        assert((i-36865)%36865==i-36865);
    }
}

pub proof fn wire_32()
    ensures ip::prefix(6,4)==seq![0u8,0u8,0u8,32u8],
{
    assert(32u32>>24==0 && 32u32>>16==0 && 32u32>>8==0) by(bit_vector);
    assert(crate::full_record::header(6)==seq![0u8,0u8,0u8,32u8]);
    assert(ip::prefix(6,4) =~= seq![0u8,0u8,0u8,32u8]);
}

/// A proposed body can occur at its own index and again one interval later.
/// A word contributes to the actual four-byte return only if it publishes.
pub proof fn full_header<C:Primitives,K:app::Checkpoint>(rows:Comparison<K>,q:nat,j:nat,
    socket:usize,body:u32,end:nat)
    requires j<q,end<=65536,body<36865,uniform_words::<C,K>(rows,q,stock(socket)),
    ensures ({
        let test=|bytes:Seq<u8>|bytes==ip::prefix(body,4);
        block_scores(rows,j,end,stock(socket),test).returned==
            credit(rows,j,body as nat,end)+credit(rows,j,body as nat+36865,end)
    }),
    decreases end,
{
    if end>0 {
        let i=(end-1) as nat;
        full_header::<C,K>(rows,q,j,socket,body,i);
        let r=rows(j,i);let cut=r.record().cut();let h=stock(socket);
        assert(r.valid::<C>(socket,256,61440,4) && r.word()==i as u16);
        let selected=h.proposed(r.word());
        assert(h.sizes()==36865);
        matches_word(r.word(),body);
        ip::prefix_class(selected,body,4);
        assert(ip::prefix(body,4).len()==4);
        let test=|bytes:Seq<u8>|bytes==ip::prefix(body,4);
        assert(test(cut.bytes)==(cut.initial_header() && selected==body));
        if i==body as nat || i==body as nat+36865 {}
    }
}

/// The replay's first source frame reports 32 ciphertext bytes, hence six
/// body bytes after accounting for the fixed overhead of 26 bytes.
pub proof fn thirty_two<C:Primitives,K:app::Checkpoint>(rows:Comparison<K>,q:nat,j:nat)
    requires j<q,uniform_words::<C,K>(rows,q,stock(0)),
    ensures ({
        let test=|bytes:Seq<u8>|bytes==seq![0u8,0u8,0u8,32u8];
        let count=block_scores(rows,j,65536,stock(0),test).returned;
        &&& count==credit(rows,j,6,65536)+credit(rows,j,36871,65536)
        &&& count<=2
    }),
{
    full_header::<C,K>(rows,q,j,0,6,65536);
    wire_32();
    assert((|bytes:Seq<u8>|bytes==ip::prefix(6,4)) =~= (|bytes:Seq<u8>|bytes==seq![0u8,0u8,0u8,32u8]));
}

/// The source population may contain other parked lengths and refusals.
pub open spec fn published_six<H:real::Checkpoint>(xs:Source<H>,m:nat)->nat
    decreases m,
{
    if m==0 {0} else {
        let i=(m-1) as nat;let r=xs(i);
        published_six(xs,i)+if r.body()==6 && r.cut().initial_header(){1nat}else{0nat}
    }
}

proof fn source_count<C:Primitives,H:real::Checkpoint>(xs:Source<H>,m:nat)
    requires source_rows::<C,H>(xs,m,stock(0)),
    ensures source_scores(xs,m,stock(0),|bytes:Seq<u8>|bytes==ip::prefix(6,4)).returned==published_six(xs,m),
    decreases m,
{
    if m>0 {
        let i=(m-1) as nat;let r=xs(i);
        source_count::<C,H>(xs,i);
        assert(r.valid::<C>(0,256,61440,4));
        ip::prefix_class(r.body(),6,4);
        assert(ip::prefix(6,4).len()==4);
    }
}

proof fn comparison_count<C:Primitives,K:app::Checkpoint>(ys:Comparison<K>,q:nat,end:nat)
    requires uniform_words::<C,K>(ys,q,stock(0)),end<=q,
    ensures comparison_scores(ys,end,stock(0),|bytes:Seq<u8>|bytes==ip::prefix(6,4)).returned<=2*end,
    decreases end,
{
    if end>0 {
        let j=(end-1) as nat;
        comparison_count::<C,K>(ys,q,j);
        full_header::<C,K>(ys,q,j,0,6,65536);
    }
}

/// Cross-multiplied lower bound on the signed source-minus-comparison gap.
/// Both denominators include all withheld calls.
pub proof fn populations<C:Primitives,H:real::Checkpoint,K:app::Checkpoint>(
    xs:Source<H>,m:nat,ys:Comparison<K>,q:nat)
    requires m>0,q>0,source_rows::<C,H>(xs,m,stock(0)),uniform_words::<C,K>(ys,q,stock(0)),
    ensures ({
        let test=|bytes:Seq<u8>|bytes==ip::prefix(6,4);
        let l=source_scores(xs,m,stock(0),test).returned;
        let r=comparison_scores(ys,q,stock(0),test).returned;
        let den=65536*q;
        &&& l==published_six(xs,m) && r<=2*q
        &&& (l*den) as int-(r*m) as int >= (published_six(xs,m)*den) as int-(2*q*m) as int
    }),
{
    source_count::<C,H>(xs,m);comparison_count::<C,K>(ys,q,q);
    let r=comparison_scores(ys,q,stock(0),|bytes:Seq<u8>|bytes==ip::prefix(6,4)).returned;
    assert(r*m<=2*q*m) by(nonlinear_arith) requires r<=2*q;
}
}
