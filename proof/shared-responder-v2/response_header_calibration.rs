//! Comparison at a common addressed initial-header window after a public sizing decision.
//! A group fixes the decision-time history, including permissible policy state and signal.
//! Source cuts and policy coins carry their conditional product law within that group.
use crate::{FrameWrite, Phase, RESPONSE_BODY, header_deadline as deadline, offer};
#[cfg(verus_keep_ghost)]
use crate::header_law::{Law, expectation, weight};
#[cfg(verus_keep_ghost)]
use crate::response_word;
use committed_application as committed;
use committed::response_cut_observer::Cut as Right;
use confined_boundary::client;
use owned_application as real;
use real::causal_sizing::Decision;
use real::response_cut_observer::Cut as Left;
use vstd::prelude::*;

verus! {

pub open spec fn domain(cap:u32)->deadline::Domain {
    deadline::Domain{prefix:Seq::empty(),cap}
}

pub open spec fn offer_for(body:Option<u32>,cap:u32)->Option<Seq<u8>> {
    match body {
        Some(b)=>Some(response_word(if b<=cap {b}else{cap})),
        None=>None,
    }
}

pub open spec fn positive<C:client::Primitives,H:real::Checkpoint>(cut:Left<H>,socket:usize,cap:u32)->bool {
    &&& cut.valid::<C>() && cut.socket==socket && cut.initial_header()
    &&& cut.count matches Some(n) && 0<n<=4
    &&& cut.work.unwrap().order().ep().response==cap
}

proof fn real_prefix<C:client::Primitives,H:real::Checkpoint>(cut:Left<H>,socket:usize,cap:u32)
    requires positive::<C,H>(cut,socket,cap),
    ensures ({let size=cut.work.unwrap().response().unwrap().ciphertext().len();
        &&& 26<=size<=26+cap && cap<=RESPONSE_BODY
        &&& cut.bytes.len()==cut.count.unwrap()
        &&& cut.bytes==response_word((size-26) as u32).take(cut.bytes.len() as int)
    }),
{
    cut.header_bytes::<C>();
    let w=cut.work.unwrap();
    let p=w.response().unwrap();
    assert(p.valid(w.order(),w.grant().unwrap()));
    assert(w.response_write().unwrap().wire()==confined_boundary::effects::frame(p.ciphertext()));
    let h=offer::word_bytes(p.ciphertext().len() as u32);
    assert(h==confined_boundary::offer::word_bytes(p.ciphertext().len() as u32));
    assert((h+p.ciphertext()).take(cut.bytes.len() as int) =~= h.take(cut.bytes.len() as int));
}

pub open spec fn represents(a:deadline::Attempt,bytes:Seq<u8>,cap:u32)->bool {
    &&& domain(cap).contains(a)
    &&& a.accepted==bytes.len()
    &&& deadline::due(a.writer,a.accepted as int)==bytes
}

fn equal_prefix(header:&[u8;4],prefix:&[u8])->(yes:bool)
    requires prefix.len()<=4,
    ensures yes==(header@.take(prefix.len() as int)==prefix@),
{
    let mut i=0;
    while i<prefix.len()
        invariant i<=prefix.len()<=4, forall|j:int| 0<=j<i ==> header@[j]==#[trigger] prefix@[j],
        decreases prefix.len()-i,
    {
        if header[i]!=prefix[i] {
            assert(header@.take(prefix.len() as int)[i as int]!=prefix@[i as int]);
            return false;
        }
        i+=1;
    }
    assert(header@.take(prefix.len() as int) =~= prefix@);
    true
}

/// Offline construction for the optimizer from *only* returned bytes and the public cap.
/// The representative may use a different payload length. It scores identically on this cut.
pub fn represent<H:real::Checkpoint,C:client::Primitives>(
    bytes:&[u8],socket:usize,cap:u32,Ghost(cut):Ghost<Left<H>>,
)->(out:Ghost<deadline::Attempt>)
    requires positive::<C,H>(cut,socket,cap),bytes@==cut.bytes,
    ensures represents(out@,cut.bytes,cap),
{
    proof {real_prefix::<C,H>(cut,socket,cap);}
    let ghost known=(cut.work.unwrap().response().unwrap().ciphertext().len()-26) as u32;
    let mut body=0u32;
    loop
        invariant body<=known<=cap<=61440,0<bytes.len()<=4,bytes@==cut.bytes,
            response_word(known).take(bytes.len() as int)==bytes@,
        decreases known-body,
    {
        let mut header=[0u8;4];
        offer::write_word(&mut header,0,body+26);
        assert(header@.subrange(0,4) =~= header@);
        if equal_prefix(&header,bytes){
            let payload=vec![0u8;body as usize+26];
            let writer=FrameWrite::new(Phase::Response,payload).unwrap();
            let ghost a=deadline::Attempt{writer,accepted:bytes.len()};
            proof {
                assert(writer.wire().skip(4) =~= payload@);
                assert(writer.wire().subrange(0,bytes.len() as int) =~= header@.take(bytes.len() as int));
                assert(writer.prefix() =~= Seq::<u8>::empty());
                assert(domain(cap).contains(a));
                assert(deadline::due(a.writer,a.accepted as int)==bytes@);
                assert(represents(a,cut.bytes,cap));
            }
            return Ghost(a);
        }
        assert(body!=known);
        body+=1;
    }
}

pub open spec fn installed<K:committed::Checkpoint>(r:Right<K>,d:Decision)->bool {
    r.initial_header() && d.body().is_some() &&
        d.body()==Some(r.work.unwrap().order().prediction().response_body)
}

/// No suppressed write is inferred from a policy decision. Either the successful
/// publication is linked, or the actual source window returned no bytes.
pub open spec fn accounted<C:client::Primitives,K:committed::Checkpoint>(
    r:Right<K>,d:Decision,socket:usize,cap:u32,count:usize,
)->bool {
    &&& r.valid::<C>() && r.socket==socket && d.socket()==socket && r.count==Some(count)
    &&& r.work matches Some(w) && w.order().ep().response==cap
    &&& installed(r,d) || r.bytes.len()==0
}

pub proof fn compare<C:client::Primitives,H:real::Checkpoint,K:committed::Checkpoint>(
    l:Left<H>,a:deadline::Attempt,r:Right<K>,d:Decision,socket:usize,cap:u32,
)
    requires positive::<C,H>(l,socket,cap),represents(a,l.bytes,cap),
        accounted::<C,K>(r,d,socket,cap,l.count.unwrap()),
    ensures !deadline::matches(a,offer_for(d.body(),cap)) ==> l.bytes!=r.bytes,
        installed(r,d) ==> (deadline::matches(a,offer_for(d.body(),cap))==(l.bytes==r.bytes)),
        r.work.unwrap().prepared().is_some() ==> r.bytes.len()==0 && l.bytes!=r.bytes,
{
    real_prefix::<C,H>(l,socket,cap);
    if r.work.unwrap().prepared().is_some() {
        committed::response_observation_bound::waiting_cut::<C,H,K>(l,r,l.count.unwrap());
    }
    if installed(r,d) {
        r.header_bytes::<C>();
        let w=r.work.unwrap(); let p=w.response().unwrap();
        assert(p.valid(w.order(),w.grant().unwrap()));
        let b=d.body().unwrap();let clipped=if b<=cap{b}else{cap};
        assert(w.order().response_packet().len()==10+clipped);
        let h=response_word(clipped);
        assert(confined_boundary::offer::word_bytes(p.ciphertext().len() as u32)==h);
        assert((h+p.ciphertext()).take(r.bytes.len() as int) =~= h.take(r.bytes.len() as int));
        assert(r.bytes==h.take(a.accepted as int));
    }
}

/// The public decision is an input to the genuine submission, before its writer
/// is sampled. Both calls use the same Sessions and numeric address.
pub fn submitted_cut<'p,C:client::Primitives,G:issued_outputs::RawPort,R:run_custody::ApplicationRoute,
    K:committed::Checkpoint,P:committed::PrivatePort<K>>(
    app:&mut committed::Sessions<'p,C,G,R,K,P>, enabled:bool, d:&Decision, count:usize,
)->(out:(Option<committed::Outcome>,Vec<u8>,Ghost<Right<K>>))
    requires old(app).valid(),old(app).pending(d.socket()).is_some(),0<count<=4,
    ensures final(app).valid(), ({let c=out.2@;let s=d.socket();
        let before=old(app).seats()[s as int].account()->Active_0;
        &&& c.valid::<C>() && c.socket==s && c.count==Some(count) && c.poll.is_none() && c.bytes==out.1@
        &&& c.work matches Some(w) && w.order().ep()==before.order().ep() && w.grant()==before.grant()
        &&& out.0.is_none()==(!enabled || d.body().is_none())
        &&& out.0.is_none() ==> c.work.unwrap().prepared()==before.prepared() && c.bytes.len()==0
        &&& out.0==Some(committed::Outcome::Published) ==> c.work.unwrap().response().is_some() &&
                d.body()==Some(c.work.unwrap().order().prediction().response_body)
        &&& (c.initial_header() && out.0==Some(committed::Outcome::Published) || c.bytes.len()==0)
            ==> accounted::<C,K>(c,*d,s,before.order().ep().response,count)
    }),
{
    let s=d.address();
    let result=app.submit_prepared_causal(enabled,d);
    let (bytes,_,receipt)=committed::response_cut_observer::sample(app,s,Some(count),None);
    (result,bytes,receipt)
}

pub type Row<H>=(Left<H>,deadline::Attempt);
pub open spec fn attempts<H:real::Checkpoint>(rows:Law<Row<H>>)->Law<deadline::Attempt>
    decreases rows.len(),
{
    if rows.len()==0 {Seq::empty()} else {
        let (row,w)=rows.last(); attempts(rows.drop_last()).push((row.1,w))
    }
}

pub open spec fn attributed<C:client::Primitives,H:real::Checkpoint>(rows:Law<Row<H>>,socket:usize,cap:u32)->bool {
    forall|i:int| 0<=i<rows.len() ==> ({
        let row=(#[trigger] rows[i]).0;
        positive::<C,H>(row.0,socket,cap) && represents(row.1,row.0.bytes,cap)
    })
}

pub open spec fn term<H:real::Checkpoint,K:committed::Checkpoint>(s:Row<H>,r:Right<K>)->nat {
    if s.0.bytes==r.bytes {0nat}else{1nat}
}

proof fn measured<C:client::Primitives,H:real::Checkpoint,K:committed::Checkpoint>(
    rows:Law<Row<H>>, socket:usize, cap:u32, d:Decision, at:spec_fn(Row<H>)->Right<K>,
)
    requires attributed::<C,H>(rows,socket,cap),
        forall|i:int| 0<=i<rows.len() ==> ({
            let row=(#[trigger] rows[i]).0;
            accounted::<C,K>(at(row),d,socket,cap,row.0.count.unwrap())
        }),
    ensures deadline::miss(attempts(rows),offer_for(d.body(),cap))
        <=expectation(rows, |s:Row<H>|term(s,at(s))),
    decreases rows.len(),
{
    if rows.len()>0 {
        let tail=rows.drop_last();let (s,w)=rows.last();
        assert forall|i:int| 0<=i<tail.len() implies (#[trigger] tail[i])==rows[i] by {};
        measured::<C,H,K>(tail,socket,cap,d,at);
        compare::<C,H,K>(s.0,s.1,at(s),d,socket,cap);
        let a=attempts(rows);
        assert(a.drop_last()==attempts(tail));
        if !deadline::matches(s.1,offer_for(d.body(),cap)) {assert(term(s,at(s))==1);}
    }
}

proof fn in_domain<H:real::Checkpoint,C:client::Primitives>(rows:Law<Row<H>>,socket:usize,cap:u32)
    requires attributed::<C,H>(rows,socket,cap),
    ensures forall|i:int| 0<=i<attempts(rows).len() ==> domain(cap).contains(#[trigger] attempts(rows)[i].0),
    decreases rows.len(),
{
    if rows.len()>0 {
        let tail=rows.drop_last();
        assert forall|i:int| 0<=i<tail.len() implies (#[trigger] tail[i])==rows[i] by {};
        in_domain::<H,C>(tail,socket,cap);
        assert forall|i:int| 0<=i<attempts(rows).len() implies domain(cap).contains(#[trigger] attempts(rows)[i].0) by {
            if i<attempts(tail).len() {assert(attempts(rows)[i]==attempts(tail)[i]);}
            else {assert(attempts(rows)[i].0==rows.last().0.1);}
        }
    }
}

pub open spec fn covered<C:client::Primitives,H:real::Checkpoint,K:committed::Checkpoint,X>(
    rows:Law<Row<H>>,coins:Law<X>,socket:usize,cap:u32,select:spec_fn(X)->Decision,
    run:spec_fn(Row<H>,X)->Right<K>,
)->bool {
    forall|i:int,j:int| 0<=i<rows.len() && 0<=j<coins.len() ==> ({
        let s=(#[trigger] rows[i]).0;let x=(#[trigger] coins[j]).0;
        accounted::<C,K>(run(s,x),select(x),socket,cap,s.0.count.unwrap())
    })
}

proof fn measured_product<C:client::Primitives,H:real::Checkpoint,K:committed::Checkpoint,X>(
    rows:Law<Row<H>>,coins:Law<X>,socket:usize,cap:u32,select:spec_fn(X)->Decision,
    run:spec_fn(Row<H>,X)->Right<K>,
)
    requires attributed::<C,H>(rows,socket,cap),covered::<C,H,K,X>(rows,coins,socket,cap,select,run),
    ensures expectation(coins,|x:X|deadline::miss(attempts(rows),offer_for(select(x).body(),cap)))<=
        expectation(coins,|x:X|expectation(rows,|s:Row<H>|term(s,run(s,x)))),
    decreases coins.len(),
{
    if coins.len()>0 {
        let prev=coins.drop_last();let (x,w)=coins.last();let at=|s:Row<H>|run(s,x);
        assert forall|j:int| 0<=j<prev.len() implies (#[trigger] prev[j])==coins[j] by {};
        measured_product::<C,H,K,X>(rows,prev,socket,cap,select,run);
        assert forall|i:int| 0<=i<rows.len() implies ({
            let s=(#[trigger] rows[i]).0;
            accounted::<C,K>(at(s),select(x),socket,cap,s.0.count.unwrap())
        }) by {assert(coins[coins.len() as int-1].0==x);}
        measured::<C,H,K>(rows,socket,cap,select(x),at);
        let lo=deadline::miss(attempts(rows),offer_for(select(x).body(),cap));
        let applied=|s:Row<H>|term(s,at(s));
        let actual=|s:Row<H>|term(s,run(s,x));
        assert(applied =~= actual);
        let hi=expectation(rows,applied);
        assert(w*lo<=w*hi) by(nonlinear_arith) requires lo<=hi;
    }
}

/// Fix one complete permitted decision-time history. Each positive source row
/// retains its weight for every conditional coin draw. The policy receives
/// only that history and coin. Right-hand publication or waiting may depend on
/// the whole row and coin and is charged by its separately returned bytes.
/// Adaptive waiting needs actual observations at this common deadline or a
/// separately proved uniform selection law; filtering to a policy's successes
/// cannot establish the source/coin product below.
pub proof fn at_deadline<C:client::Primitives,H:real::Checkpoint,K:committed::Checkpoint,Past,X>(
    past:Past,socket:usize,cap:u32,rows:Law<Row<H>>,coins:Law<X>,
    policy:spec_fn(Past,X)->Decision,run:spec_fn(Row<H>,X)->Right<K>,
    bins:Seq<deadline::Bin>,winner:Option<Seq<u8>>,
)
    requires attributed::<C,H>(rows,socket,cap),cap<=RESPONSE_BODY,
        forall|x:X| (#[trigger] policy(past,x)).socket()==socket,
        covered::<C,H,K,X>(rows,coins,socket,cap,|x:X|policy(past,x),run),
        deadline::calibrated(attempts(rows),domain(cap),bins),deadline::selected(bins,winner),
    ensures weight(coins)*deadline::miss(attempts(rows),winner)<=
        expectation(coins,|x:X|expectation(rows,|s:Row<H>|term(s,run(s,x)))),
{
    in_domain::<H,C>(rows,socket,cap);
    let select=|x:X|policy(past,x);
    let action=|x:X|offer_for(select(x).body(),cap);
    assert forall|x:X| domain(cap).permits(#[trigger] action(x)) by {
        if let Some(b)=select(x).body() {
            let n=if b<=cap{b}else{cap};
            assert(response_word(n).take(0) =~= Seq::<u8>::empty());
            assert(response_word(n).skip(0) =~= response_word(n));
            let dom=domain(cap);
            let bytes=response_word(n);
            assert(action(x)==Some(bytes) && n<=dom.cap);
            assert(dom.prefix==response_word(n).take(dom.prefix.len() as int));
            assert(bytes==response_word(n).skip(dom.prefix.len() as int));
            assert(exists|b:u32| b<=dom.cap &&
                dom.prefix==#[trigger]response_word(b).take(dom.prefix.len() as int) &&
                bytes==response_word(b).skip(dom.prefix.len() as int));
        } else {
            assert(action(x).is_none());
        }
    }
    deadline::optimal(attempts(rows),domain(cap),bins,winner,coins,action);
    measured_product::<C,H,K,X>(rows,coins,socket,cap,select,run);
    let scored=|x:X|deadline::miss(attempts(rows),action(x));
    let chosen=|x:X|deadline::miss(attempts(rows),offer_for(select(x).body(),cap));
    assert(scored =~= chosen);
}
}
