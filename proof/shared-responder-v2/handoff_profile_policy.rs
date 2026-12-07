/// Choose an addressed game operand from a table available at the public decision time.
pub mod handoff_profile_policy {
use super::{header_deadline as deadline, offer, response_word, RESPONSE_BODY};
use owned_application::causal_sizing::{self, Decision, PublicSizing};
use vstd::prelude::*;

verus! {

struct Forecast { socket: usize, body: Option<u32> }

impl PublicSizing for Forecast {
    type Past = (usize, Option<u32>);
    closed spec fn past(&self) -> Self::Past { (self.socket, self.body) }
    open spec fn rule() -> spec_fn(Self::Past,usize)->Option<u32> {
        |past:Self::Past,socket:usize| if past.0==socket {past.1} else {None}
    }
    fn choose(&self, socket:usize) -> (body:Option<u32>) {
        if self.socket == socket { self.body } else { None }
    }
}

pub open spec fn word_for(body:Option<u32>) -> Option<Seq<u8>> {
    match body {Some(n)=>Some(response_word(n)),None=>None}
}

// Decode only a full, legally bounded length from the already available public table.
fn decode(cap:u32, bytes:&[u8]) -> (body:Option<u32>)
    ensures body matches Some(n) ==> n<=cap && n<=RESPONSE_BODY,
        forall|n:u32| n<=cap && n<=RESPONSE_BODY && bytes@==#[trigger] response_word(n)
            ==> body==Some(n),
{
    if bytes.len()!=4 {return None;}
    let count=offer::read_word(bytes,0);
    proof {
        assert forall|n:u32| n<=cap && n<=RESPONSE_BODY && bytes@==#[trigger] response_word(n)
            implies count as int==26+n as int by {
            let v=(26+n) as u32;
            assert(v==((v>>24) as u8 as u32)*16777216u32+((v>>16) as u8 as u32)*65536u32
                +((v>>8) as u8 as u32)*256u32+(v as u8 as u32)) by(bit_vector);
        }
    }
    if count<26 {return None;}
    let n=count-26;
    if n<=cap && n<=RESPONSE_BODY as u32 {Some(n)} else {None}
}

/// The public table is fixed for this addressed history before the game call.
/// Calibration against a release's stopped source law is a separate premise.
pub fn from_public_bins(socket:usize, cap:u32, bins:&[deadline::Bin]) -> (d:Decision)
    ensures d.socket()==socket,
        d.body() matches Some(n) ==> n<=cap && n<=RESPONSE_BODY,
        cap<=RESPONSE_BODY && (forall|i:int| 0<=i<bins.len()
            ==> (deadline::Domain{prefix:Seq::empty(),cap}).permits(Some(#[trigger] bins@[i].bytes@)))
            ==> deadline::selected(bins@,word_for(d.body())),
{
    let winner=deadline::publish(bins);
    let body=match winner {
        Some(bytes)=>{
            let n=decode(cap,bytes);
            proof {
                if cap<=RESPONSE_BODY && (forall|i:int| 0<=i<bins.len()
                    ==> (deadline::Domain{prefix:Seq::empty(),cap}).permits(Some(#[trigger] bins@[i].bytes@))) {
                    let i=choose|i:int| 0<=i<bins.len() && #[trigger] bins@[i].bytes@==bytes@
                        && forall|j:int| 0<=j<bins.len() ==> #[trigger] bins@[j].weight<=bins@[i].weight;
                    assert((deadline::Domain{prefix:Seq::empty(),cap}).permits(Some(bins@[i].bytes@)));
                    let actual=choose|v:u32| v<=cap && Seq::<u8>::empty()==#[trigger] response_word(v).take(0)
                        && bytes@==response_word(v).skip(0);
                    assert(response_word(actual).skip(0) =~= response_word(actual));
                    assert(n==Some(actual));
                }
            }
            n
        },
        None=>None,
    };
    causal_sizing::decide(&Forecast{socket,body},socket)
}

/// Build the addressed decision from a public reference distribution for this history.
/// The weighted observations must be available independently of the current protected return.
pub fn from_public_profile(socket:usize, cap:u32, reference:&[deadline::Observation])
    -> (out:(Decision,Ghost<Option<Seq<deadline::Bin>>>))
    ensures out.0.socket()==socket,
        out.1@.is_some()==(reference.len()>0 && cap<=RESPONSE_BODY && deadline::total(reference@)<=u64::MAX),
        out.1@.is_none() ==> out.0.body().is_none(),
        out.1@ matches Some(bins) ==> ({
            let domain=deadline::Domain{prefix:Seq::empty(),cap};
            &&& deadline::from_profile(bins,domain,reference@)
            &&& deadline::selected(bins,word_for(out.0.body()))
        }),
{
    if !reference.is_empty() {
        let prefix:&[u8]=&[];
        assert(prefix@ =~= Seq::<u8>::empty());
        if let Some(bins)=deadline::prepare(cap,prefix,reference) {
            let ghost table=bins@;
            let ghost dom=deadline::Domain{prefix:Seq::empty(),cap};
            assert(deadline::from_profile(table,dom,reference@));
            assert forall|i:int| 0<=i<table.len() implies dom.permits(Some(#[trigger] table[i].bytes@)) by {
                assert(dom.permits(Some(bins@[i].bytes@)) && bins@[i].weight==deadline::score(reference@,bins@[i].bytes@));
            }
            let d=from_public_bins(socket,cap,&bins);
            assert(deadline::selected(table,word_for(d.body())));
            return (d,Ghost(Some(table)));
        }
    }
    (causal_sizing::decide(&Forecast{socket,body:None},socket),Ghost(None))
}
}
}
