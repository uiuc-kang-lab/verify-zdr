//! Exact finite-probability receipt postprocessing reduction.
//! This is a checked cryptographic game hop, not a proof of Noise security.
use vstd::prelude::*;
use confined_boundary::{client, composition::Transport, effects};

verus! {

/// A finite experiment with a uniform tape has one outcome per tape value.
/// Repeated outcomes retain their multiplicity. The probability of `accept`
/// is `count(samples, accept) / samples.len()` when the length is positive.
pub open spec fn count<X>(samples:Seq<X>,accept:spec_fn(X)->bool)->nat
    decreases samples.len(),
{
    if samples.len()==0 { 0 }
    else { count(samples.drop_last(),accept)+if accept(samples.last()) { 1nat } else { 0nat } }
}

pub open spec fn mapped<X,Y>(samples:Seq<X>,f:spec_fn(X)->Y)->Seq<Y> {
    Seq::new(samples.len(),|i:int|f(samples[i]))
}

pub open spec fn gap(left:nat,right:nat)->nat {
    if left>=right { (left-right) as nat } else { (right-left) as nat }
}

pub proof fn count_bounds<X>(samples:Seq<X>,accept:spec_fn(X)->bool)
    ensures count(samples,accept)<=samples.len(),
    decreases samples.len(),
{
    if samples.len()>0 { count_bounds(samples.drop_last(),accept); }
}

/// A constructed adversary: run the public transformation and then the original
/// distinguisher. This identity, rather than assumed secrecy, is the reduction.
pub proof fn pullback<X,Y>(samples:Seq<X>,f:spec_fn(X)->Y,d:spec_fn(Y)->bool)
    ensures count(mapped(samples,f),d)==count(samples,|x:X|d(f(x))),
    decreases samples.len(),
{
    if samples.len()>0 {
        pullback(samples.drop_last(),f,d);
        assert(mapped(samples,f).drop_last() =~= mapped(samples.drop_last(),f));
        assert(mapped(samples,f).last()==f(samples.last()));
    }
}

/// Both experiments use N equiprobable tapes. Their postprocessed acceptance
/// gap is exactly the acceptance gap of the constructed base distinguisher.
pub proof fn exact_advantage<X,Y>(left:Seq<X>,right:Seq<X>,f:spec_fn(X)->Y,d:spec_fn(Y)->bool)
    requires 0<left.len(),left.len()==right.len(),
    ensures mapped(left,f).len()==left.len(),mapped(right,f).len()==right.len(),
        gap(count(mapped(left,f),d),count(mapped(right,f),d))
        ==gap(count(left,|x:X|d(f(x))),count(right,|x:X|d(f(x)))),
{
    pullback(left,f,d);
    pullback(right,f,d);
}

pub open spec fn bounded<X>(left:Seq<X>,right:Seq<X>,bound:nat)->bool {
    forall|d:spec_fn(X)->bool| gap(count(left,d),count(right,d))<=bound
}

/// Dividing both sides by the same positive N gives an exact rational bound.
/// No independence, PRF, collision-resistance or random-oracle axiom is used.
pub proof fn data_processing<X,Y>(left:Seq<X>,right:Seq<X>,f:spec_fn(X)->Y,bound:nat)
    requires 0<left.len(),left.len()==right.len(),bounded(left,right,bound),
    ensures bounded(mapped(left,f),mapped(right,f),bound),
{
    assert forall|d:spec_fn(Y)->bool|
        gap(count(mapped(left,f),d),count(mapped(right,f),d))<=bound by {
        exact_advantage(left,right,f,d);
        assert(gap(count(left,|x:X|d(f(x))),count(right,|x:X|d(f(x))))<=bound);
    }
}

/// A common-tape coupling can also establish a bound without an assumed base
/// distinguishing bound. Count every tape on which the base views disagree.
pub open spec fn disagreements<X>(left:Seq<X>,right:Seq<X>)->nat
    recommends left.len()==right.len(),
    decreases left.len(),
{
    if left.len()==0 { 0 }
    else { disagreements(left.drop_last(),right.drop_last())
        +if left.last()==right.last() { 0nat } else { 1nat } }
}

pub proof fn coupling_bound<X>(left:Seq<X>,right:Seq<X>,d:spec_fn(X)->bool)
    requires left.len()==right.len(),
    ensures gap(count(left,d),count(right,d))<=disagreements(left,right),
    decreases left.len(),
{
    if left.len()>0 {
        coupling_bound(left.drop_last(),right.drop_last(),d);
        if left.last()==right.last() { assert(d(left.last())==d(right.last())); }
    }
}

/// Receipt eligibility and truncation/failure are explicit allowed observations.
/// This theorem does not prove that their occurrence is independent of secrets.
pub struct ReceiptInput {
    pub ciphertext:Seq<u8>,
    pub attempted:bool,
    pub cut:nat,
}

pub open spec fn valid_input(input:ReceiptInput)->bool {
    input.ciphertext.len()<=61466 && input.cut<=36
}

pub open spec fn receipt<D:effects::Hash>(input:ReceiptInput)->Seq<u8> {
    if input.attempted {
        effects::frame(D::digest(input.ciphertext)@).take(input.cut as int)
    } else { Seq::empty() }
}

pub open spec fn receipts<D:effects::Hash>(inputs:Seq<ReceiptInput>)->Seq<Seq<u8>> {
    mapped(inputs,|input:ReceiptInput|receipt::<D>(input))
}

pub proof fn receipt_prefix_length<D:effects::Hash>(input:ReceiptInput)
    requires valid_input(input),
    ensures receipt::<D>(input).len()==if input.attempted { input.cut } else { 0nat },
{}

/// Local ideal-oracle cost contract: one public digest evaluation consumes one
/// query and exactly its input length. It assumes no cryptographic security.
pub trait DigestOracle<D:effects::Hash> {
    spec fn calls(&self)->nat;
    spec fn bytes(&self)->nat;
    fn evaluate(&mut self,input:&[u8])->(digest:[u8;32])
        ensures digest==D::digest(input@),final(self).calls()==old(self).calls()+1,
            final(self).bytes()==old(self).bytes()+input@.len(),
    ;
}

/// Executable simulator for the constructed distinguisher. Its output and
/// oracle-query accounting are checked together, not independently asserted.
pub fn simulate_receipt<D:effects::Hash,O:DigestOracle<D>>(oracle:&mut O,ciphertext:&[u8],
    attempted:bool,cut:usize)->(out:Vec<u8>)
    requires ciphertext.len()<=61466,cut<=36,
    ensures out@==receipt::<D>(ReceiptInput{ciphertext:ciphertext@,attempted,cut:cut as nat}),
        final(oracle).calls()==old(oracle).calls()+if attempted { 1nat } else { 0nat },
        final(oracle).bytes()==old(oracle).bytes()+if attempted { ciphertext@.len() } else { 0nat },
{
    let mut out=Vec::new();
    if !attempted { return out; }
    let digest=oracle.evaluate(ciphertext);
    let mut frame=[0u8;36];
    confined_boundary::offer::write_word(&mut frame[..],0,32);
    let mut i=0usize;
    while i<32
        invariant i<=32,frame@.subrange(0,4)==confined_boundary::offer::word_bytes(32),
            forall|j:int| 0<=j<i ==> #[trigger] frame@[4+j]==digest@[j],
        decreases 32-i,
    {
        frame[4+i]=digest[i];
        i+=1;
    }
    proof {
        assert forall|j:int| 0<=j<36 implies frame@[j]==#[trigger] effects::frame(digest@)[j] by {
            if j<4 { assert(frame@.subrange(0,4)[j]==frame@[j]); }
            else { assert(frame@[4+(j-4)]==digest@[j-4]); }
        }
        assert(frame@ =~= effects::frame(digest@));
    }
    let mut k=0usize;
    while k<cut
        invariant k<=cut,cut<=36,out@==frame@.take(k as int),
        decreases cut-k,
    {
        out.push(frame[k]);
        k+=1;
        proof { assert(out@ =~= frame@.take(k as int)); }
    }
    out
}

/// Keep the existing observation as well as the added receipt: the theorem
/// does not get secrecy by discarding information the adversary already has.
pub open spec fn augmented<D:effects::Hash>(inputs:Seq<ReceiptInput>)->(Seq<ReceiptInput>,Seq<Seq<u8>>) {
    (inputs,receipts::<D>(inputs))
}

pub open spec fn queries(inputs:Seq<ReceiptInput>)->nat
    decreases inputs.len(),
{
    if inputs.len()==0 { 0 }
    else { queries(inputs.drop_last())+if inputs.last().attempted { 1nat } else { 0nat } }
}

pub open spec fn hashed_bytes(inputs:Seq<ReceiptInput>)->nat
    decreases inputs.len(),
{
    if inputs.len()==0 { 0 }
    else { hashed_bytes(inputs.drop_last())+if inputs.last().attempted { inputs.last().ciphertext.len() } else { 0nat } }
}

pub proof fn finite_query_cost<D:effects::Hash>(inputs:Seq<ReceiptInput>)
    requires forall|i:int| 0<=i<inputs.len() ==> valid_input(#[trigger] inputs[i]),
    ensures queries(inputs)<=inputs.len(),hashed_bytes(inputs)<=61466*queries(inputs),
        receipts::<D>(inputs).len()==inputs.len(),
    decreases inputs.len(),
{
    if inputs.len()>0 {
        assert forall|i:int| 0<=i<inputs.drop_last().len()
            implies valid_input(#[trigger] inputs.drop_last()[i]) by { assert(inputs.drop_last()[i]==inputs[i]); }
        finite_query_cost::<D>(inputs.drop_last());
        assert(valid_input(inputs.last()));
    }
}

pub proof fn receipt_zero_loss<D:effects::Hash>(left:Seq<Seq<ReceiptInput>>,right:Seq<Seq<ReceiptInput>>,bound:nat)
    requires 0<left.len(),left.len()==right.len(),bounded(left,right,bound),
    ensures bounded(mapped(left,|x:Seq<ReceiptInput>|augmented::<D>(x)),
        mapped(right,|x:Seq<ReceiptInput>|augmented::<D>(x)),bound),
{
    data_processing(left,right,|x:Seq<ReceiptInput>|augmented::<D>(x),bound);
}

pub proof fn two_frames<T:Transport>(events:Seq<effects::Emission<T>>)
    requires events.len()==2,
    ensures effects::framed(events)==effects::frame(events[0].bytes())+effects::frame(events[1].bytes()),
{
    reveal_with_fuel(effects::framed,3);
    assert(events.drop_last().drop_last() =~= Seq::<effects::Emission<T>>::empty());
    assert(events.drop_last().last()==events[0]);
    assert(events.last()==events[1]);
}

/// Correspondence harness, checked by calling the actual production function.
/// It is not a replacement protocol implementation. The result binds the hash
/// to authenticated incoming ciphertext, never plaintext or caller-selected data.
pub fn production_request<I:effects::Io,T:Transport,D:effects::Hash>(io:&mut I,
    session:client::Established<T>,id:&[u8;8],body:&[u8],record:&mut[u8],encrypted:&mut[u8],
    incoming:&mut[u8],plaintext:&mut[u8]) -> (report:effects::Report<Result<(u8,usize),effects::Error>,T>)
    requires session.valid(),
    ensures effects::trace_of(old(io).observed(),final(io).observed(),report.events@),
        report.events@.len()==2 ==> effects::extension(old(io).observed(),final(io).observed(),
            effects::frame(report.events@[0].bytes())+effects::frame(report.events@[1].bytes())),
        report.events@.len()==2 ==> exists|n:int,before:T|
            26<=n<=final(incoming)@.len()
            && before.session()==session.transport().session()
            && before.incoming(final(incoming)@.take(n))==Some(final(plaintext)@.take(n-16))
            && report.events@[1].bytes()==D::digest(final(incoming)@.take(n))@,
{
    let report=effects::request::<I,T,D>(io,session,id,body,record,encrypted,incoming,plaintext);
    proof { if report.events@.len()==2 { two_frames(report.events@); } }
    report
}

/// Exact receipt bytes and any partial frame are public postprocessing of the
/// authenticated ciphertext. The digest's mathematical definition is irrelevant.
pub proof fn production_receipt_prefix<D:effects::Hash,T:Transport>(incoming:Seq<u8>,
    events:Seq<effects::Emission<T>>,n:int,cut:nat)
    requires 0<=n<=incoming.len(),events.len()==2,
        events[1].bytes()==D::digest(incoming.take(n))@,cut<=36,
    ensures effects::frame(events[1].bytes()).take(cut as int)
        ==receipt::<D>(ReceiptInput{ciphertext:incoming.take(n),attempted:true,cut}),
{}

}
