//! Completed private reads in the genuine and prepared-mailbox clients.
use confined_inference::{tokenizer, v3_prompt as prompt, v3_wire as wire};
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
use vstd::string::StringSliceAdditionalSpecFns;
#[path = "prompt_admission.rs"]
mod admission;
#[path = "mailbox_owner.rs"]
mod owner;

verus! {
pub open spec fn accepted(input: Seq<u8>) -> bool {
    vstd::utf8::valid_utf8(input) && prompt::prepared_model(input).is_ok()
}

pub open spec fn canonical(input: Seq<u8>, body: Seq<u8>) -> bool {
    let ids = prompt::prepared_model(input).unwrap();
    &&& accepted(input)
    &&& body.len() == wire::REQUEST_BYTES
    &&& wire::word_at(body, 0) == wire::QUERY
    &&& wire::word_at(body, 4) as nat == ids.len()
    &&& forall|j: int| 0 <= j < prompt::PREFILL_SLOTS ==>
        #[trigger] wire::word_at(body, 8 + 4*j) == (if j < ids.len() { ids[j] } else { 0 })
}

// Both source wrappers call these same preparation and encoding functions.
fn encode(text: &str, body: &mut [u8; wire::REQUEST_BYTES]) -> (ok: bool)
    ensures ok == prompt::prepared_model(text.spec_bytes()).is_ok(),
            ok ==> canonical(text.spec_bytes(), final(body)@),
            !ok ==> final(body)@ == old(body)@,
{
    proof { vstd::utf8::encode_utf8_valid_utf8(text@); }
    let mut ids = [0; prompt::PREFILL_SLOTS];
    match prompt::prepare(text, &mut ids) {
        Ok(n) => {
            wire::encode_request(&ids, n as u32, body);
            assert forall|j: int| 0 <= j < prompt::PREFILL_SLOTS implies
                #[trigger] wire::word_at(body@, 8 + 4*j) ==
                    (if j < n { ids@.take(n as int)[j] } else { 0 }) by {
                assert(wire::word_at(body@, 8+4*j) == ids@[j]);
                if j >= n { assert(ids@[j] == 0); }
                else { assert(ids@.take(n as int)[j] == ids@[j]); }
            }
            true
        },
        Err(_) => false,
    }
}

// The genuine reader rejects a full 65-byte buffer before UTF-8 conversion.
pub fn genuine(input: &[u8]) -> (out: Option<[u8; wire::REQUEST_BYTES]>)
    ensures out.is_some() == accepted(input@),
            out.is_some() ==> canonical(input@, out.unwrap()@),
{
    if input.len() > prompt::INPUT_BYTES { return None; }
    let text = tokenizer::utf8(input).ok()?;
    let mut body = [0; wire::REQUEST_BYTES];
    if encode(text, &mut body) { Some(body) } else { None }
}

proof fn tag(body: Seq<u8>)
    requires body.len() == wire::REQUEST_BYTES, wire::word_at(body, 0) == wire::QUERY,
    ensures owner::success_envelope(body),
{
    let (a,b,c,d) = (body[0],body[1],body[2],body[3]);
    assert(a == 86 && b == 51 && c == 81 && d == 49) by(bit_vector)
        requires (((a as u32)<<24)|((b as u32)<<16)|((c as u32)<<8)|d as u32) == 0x56335131u32;
}

// The pinned encoder starts with zero output, including on refused input.
pub fn mailbox(input: &[u8]) -> (body: [u8; wire::REQUEST_BYTES])
    ensures owner::success_envelope(body@) == accepted(input@),
            accepted(input@) ==> canonical(input@, body@),
            !accepted(input@) ==> forall|i: int| 0 <= i < body.len() ==> body[i] == 0,
{
    let mut body = [0; wire::REQUEST_BYTES];
    if let Ok(text) = tokenizer::utf8(input) {
        if encode(text, &mut body) { proof { tag(body@); } }
    }
    body
}

pub proof fn same_envelope(input: Seq<u8>, left: Seq<u8>, right: Seq<u8>)
    requires canonical(input, left), canonical(input, right),
    ensures left == right,
{
    assert forall|i: int| 0 <= i < left.len() implies left[i] == right[i] by {
        let k = 4*(i/4);
        if k >= 8 {
            let j = (k-8)/4;
            assert(k == 8+4*j && 0 <= j < prompt::PREFILL_SLOTS);
            assert(wire::word_at(left,8+4*j) == wire::word_at(right,8+4*j));
        }
        assert(wire::word_at(left,k) == wire::word_at(right,k));
        let (a,b,c,d) = (left[k],left[k+1],left[k+2],left[k+3]);
        let (w,x,y,z) = (right[k],right[k+1],right[k+2],right[k+3]);
        assert(a==w && b==x && c==y && d==z) by(bit_vector)
            requires (((a as u32)<<24)|((b as u32)<<16)|((c as u32)<<8)|d as u32)
                == (((w as u32)<<24)|((x as u32)<<16)|((y as u32)<<8)|z as u32);
    }
    assert(left =~= right);
}

// The build-time checker accepts exactly the canonical fixed public worker
// request. This connects the supervisor's bytes to the verified tokenizer.
fn check_hello_request(candidate:&[u8])->(ok:bool)
    ensures ok==canonical(b"hello"@,candidate@),
{
    let Some(expected)=genuine(b"hello") else {return false;};
    proof {if canonical(b"hello"@,candidate@) {
        same_envelope(b"hello"@,candidate@,expected@);
    }}
    if candidate.len()!=expected.len() {return false;}
    let mut i=0usize;
    while i<candidate.len()
        invariant i<=candidate.len()==expected.len(), canonical(b"hello"@,expected@),
            canonical(b"hello"@,candidate@) ==> candidate@==expected@,
            forall|j:int| 0<=j<i ==> #[trigger] candidate@[j]==expected@[j],
        decreases candidate.len()-i,
    {
        if candidate[i]!=expected[i] {return false;}
        i+=1;
    }
    assert(candidate@ =~= expected@);
    true
}

pub fn compare(input: &[u8]) -> (out: (Option<[u8; wire::REQUEST_BYTES]>, [u8; wire::REQUEST_BYTES]))
    ensures out.0.is_some() == owner::success_envelope(out.1@),
            out.0.is_some() ==> out.0.unwrap()@ == out.1@,
{
    let client = genuine(input);
    let local = mailbox(input);
    proof { if client.is_some() { same_envelope(input@, client.unwrap()@, local@); } }
    (client, local)
}
// Dedicated endpoints bind every completed encoder return for this epoch to
// its private input. Failure, cutoff by the observer, and absent returns
// need not be synchronized to obtain the implication for a sent request.
pub proof fn input_at_wire(t: Seq<owner::PreparedEvent>, local: Seq<u8>)
    requires forall|i: int| 0 <= i < t.len() ==> match #[trigger] t[i] {
        owner::PreparedEvent::EncoderReturn(body) => body == local, _ => true,
    },
    ensures ({
        let s = owner::prepared_run(t);
        &&& s.decision.is_some() && s.decision.unwrap().is_some() ==>
            owner::success_envelope(local) && s.decision == Some(Some(local))
        &&& owner::run(s.work).sent ==> owner::success_envelope(local) && s.decision == Some(Some(local))
    }),
    decreases t.len()
{
    owner::prepared_request_at_stop(t);
    if t.len() > 0 {
        let p = t.drop_last();
        assert forall|i: int| 0 <= i < p.len() implies match #[trigger] p[i] {
            owner::PreparedEvent::EncoderReturn(body) => body == local, _ => true,
        } by { assert(p[i] == t[i]); }
        input_at_wire(p, local);
        assert(t[t.len()-1] == t.last());
    }
}

// On independent ordinary preparations of the same completed read, bind
// the genuine network plaintext to the one possible protected evaluation.
pub proof fn genuine_worker_input(t: Seq<owner::PreparedEvent>, input: Seq<u8>,
                                  client: Option<Seq<u8>>, local: Seq<u8>)
    requires client.is_some() == accepted(input),
             client.is_some() ==> canonical(input, client.unwrap()),
             owner::success_envelope(local) == accepted(input),
             accepted(input) ==> canonical(input, local),
             forall|i: int| 0 <= i < t.len() ==> match #[trigger] t[i] {
                 owner::PreparedEvent::EncoderReturn(body) => body == local, _ => true,
             },
    ensures owner::run(owner::prepared_run(t).work).sent ==> client.is_some(),
            owner::prepared_inputs(t).len() <= 1,
            owner::prepared_inputs(t).len() > 0 ==> client.is_some() &&
                owner::prepared_inputs(t) == seq![client.unwrap()],
{
    owner::prepared_request_at_stop(t);
    input_at_wire(t, local);
    if accepted(input) { same_envelope(input, client.unwrap(), local); }
}

// Read sizes and interruptions can differ. A stalled invocation has no
// return event. EOF is meaningful only at the end of this finite stream.
pub enum ReadReturn { Chunk(Seq<u8>), Interrupt, Eof, Error }
pub enum End { Pending, Complete, Failed }
pub struct ReadState { pub bytes: Seq<u8>, pub end: End }

pub open spec fn read_step(s: ReadState, e: ReadReturn) -> ReadState {
    if s.end != End::Pending { s }
    else {
        match e {
            ReadReturn::Chunk(b) => ReadState {
                bytes: s.bytes + b,
                end: if s.bytes.len() + b.len() == 65 { End::Complete } else { End::Pending },
            },
            ReadReturn::Eof => ReadState { end: End::Complete, ..s },
            ReadReturn::Error => ReadState { end: End::Failed, ..s },
            ReadReturn::Interrupt => s,
        }
    }
}

pub open spec fn read(t: Seq<ReadReturn>) -> ReadState decreases t.len() {
    if t.len() == 0 { ReadState { bytes: Seq::empty(), end: End::Pending } }
    else { read_step(read(t.drop_last()), t.last()) }
}

pub open spec fn stream_returns(input: Seq<u8>, t: Seq<ReadReturn>) -> bool decreases t.len() {
    if t.len() == 0 { true }
    else {
        let p = t.drop_last();
        let s = read(p);
        &&& stream_returns(input, p)
        &&& s.end == End::Pending
        &&& match t.last() {
            ReadReturn::Chunk(b) => {
                let n = s.bytes.len() + b.len();
                &&& b.len() > 0 && n <= 65 && n <= input.len()
                &&& b == input.subrange(s.bytes.len() as int, n as int)
            },
            ReadReturn::Eof => s.bytes.len() == input.len(),
            _ => true,
        }
    }
}

pub proof fn bounded_stream_prefix(input: Seq<u8>, t: Seq<ReadReturn>)
    requires stream_returns(input, t),
    ensures ({
        let s = read(t);
        &&& s.bytes.len() <= 65 && s.bytes.len() <= input.len()
        &&& s.bytes == input.take(s.bytes.len() as int)
        &&& s.end == End::Pending ==> s.bytes.len() < 65
        &&& s.end == End::Complete ==> s.bytes == input.take(if input.len() < 65 { input.len() as int } else { 65 })
    }),
    decreases t.len()
{
    if t.len() == 0 {
        assert(input.take(0) =~= Seq::<u8>::empty());
    } else {
        let p = t.drop_last();
        bounded_stream_prefix(input, p);
        if let ReadReturn::Chunk(b) = t.last() {
            let before = read(p).bytes;
            assert(before + b =~= input.take((before.len()+b.len()) as int));
        }
    }
}

pub proof fn independently_completed_reads(input: Seq<u8>, a: Seq<ReadReturn>, b: Seq<ReadReturn>)
    requires stream_returns(input, a), stream_returns(input, b),
             read(a).end == End::Complete, read(b).end == End::Complete,
    ensures read(a).bytes == read(b).bytes,
            accepted(read(a).bytes) == accepted(input),
{
    bounded_stream_prefix(input, a);
    bounded_stream_prefix(input, b);
    if input.len() <= 65 { assert(input.take(input.len() as int) =~= input); }
}

pub open spec fn read_decision(s: ReadState) -> Option<bool> {
    match s.end {
        End::Pending => None,
        End::Failed => Some(false),
        End::Complete => Some(accepted(s.bytes)),
    }
}

// Verdict implied by the read prefix. Computing and reporting a verdict
// can occur later. Read errors and completed invalid inputs both reject.
pub proof fn decision_at_read_cut(input: Seq<u8>, t: Seq<ReadReturn>)
    requires stream_returns(input, t),
    ensures read_decision(read(t)) == match read(t).end {
        End::Pending => None, End::Failed => Some(false), End::Complete => Some(accepted(input)),
    },
{
    if read(t).end == End::Complete { independently_completed_reads(input, t, t); }
}

// The owner may have a terminal verdict that has not reached the observer.
pub open spec fn reported_at_cut(t: Seq<ReadReturn>, posted: bool) -> Option<bool> {
    if posted { read_decision(read(t)) } else { None }
}

pub proof fn invalid_input_cannot_report_accept(input: Seq<u8>, t: Seq<ReadReturn>, posted: bool)
    requires stream_returns(input, t), !accepted(input),
    ensures reported_at_cut(t, posted) != Some(true),
{
    decision_at_read_cut(input, t);
}

pub open spec fn enrolled_tokenizer() -> bool {
    admission::tables() && admission::composition_rows() &&
        admission::decomposition_rows() && admission::ascii_template()
}

// All ordinary reader outcomes for the enrolled profile. On a bounded stream
// only EOF can complete the read, even if all payload bytes have already arrived.
pub proof fn enrolled_read_cut(input: Seq<u8>, t: Seq<ReadReturn>)
    requires enrolled_tokenizer(), stream_returns(input,t),
    ensures accepted(input) == (input.len()<=prompt::INPUT_BYTES && vstd::utf8::valid_utf8(input)),
            read_decision(read(t)) == match read(t).end {
                End::Pending => None, End::Failed => Some(false),
                End::Complete => Some(input.len()<=prompt::INPUT_BYTES && vstd::utf8::valid_utf8(input)),
            },
            input.len()<=prompt::INPUT_BYTES ==> ((read(t).end==End::Complete) ==
                (t.len()>0 && t.last()==ReadReturn::Eof)),
            (read(t).end==End::Failed) == (t.len()>0 && t.last()==ReadReturn::Error),
{
    if input.len()<=prompt::INPUT_BYTES && vstd::utf8::valid_utf8(input) {
        admission::bounded_prompt(input);
    }
    decision_at_read_cut(input,t);
    if t.len()>0 {
        bounded_stream_prefix(input,t.drop_last());
    }
}

// A helper failure can reach the owner even when the input would succeed.
// Only model a posted decision once the observer under consideration can see it.
pub enum Report { Hidden, Reader, HelperFailed }
pub open spec fn owner_report(t:Seq<ReadReturn>, report:Report)->Option<bool> {
    match report {
        Report::Hidden=>None,
        Report::Reader=>read_decision(read(t)),
        Report::HelperFailed=>Some(false),
    }
}

// On a valid bounded input these two disjoint indicators fully determine
// what a stopped observer sees. They can be compared across different reads.
pub open spec fn posted_eof(t:Seq<ReadReturn>, report:Report)->bool {
    report==Report::Reader && t.len()>0 && t.last()==ReadReturn::Eof
}
pub open spec fn posted_failure(t:Seq<ReadReturn>, report:Report)->bool {
    report==Report::HelperFailed ||
        (report==Report::Reader && t.len()>0 && t.last()==ReadReturn::Error)
}

pub proof fn paired_reports(input:Seq<u8>,a:Seq<ReadReturn>,ra:Report,b:Seq<ReadReturn>,rb:Report)
    requires enrolled_tokenizer(),input.len()<=prompt::INPUT_BYTES,vstd::utf8::valid_utf8(input),
        stream_returns(input,a),stream_returns(input,b),
    ensures (owner_report(a,ra)==owner_report(b,rb)) ==
        (posted_eof(a,ra)==posted_eof(b,rb) && posted_failure(a,ra)==posted_failure(b,rb)),
{
    enrolled_read_cut(input,a);
    enrolled_read_cut(input,b);
}

// Signed differences of real and ideal mass in a single public history.
// Use a common denominator for rational laws. Histories include the stop.
pub struct DecisionMass { pub absent: int, pub reject: int, pub accept: int }
pub open spec fn pos(x: int) -> int { if x > 0 { x } else { 0 } }
pub open spec fn coarse(d: DecisionMass) -> int { pos(d.absent + d.reject + d.accept) }
pub open spec fn refined(d: DecisionMass) -> int { pos(d.absent) + pos(d.reject) + pos(d.accept) }
pub open spec fn extra(d: DecisionMass) -> int {
    let p = refined(d);
    let n = pos(-d.absent) + pos(-d.reject) + pos(-d.accept);
    if p < n { p } else { n }
}
pub open spec fn selected(x: int, take: bool) -> int { if take { x } else { 0 } }
pub proof fn optimal_report_test(d: DecisionMass, a: bool, r: bool, y: bool)
    ensures
        selected(d.absent,a) + selected(d.reject,r) + selected(d.accept,y) <= refined(d),
        selected(d.absent,d.absent>0) + selected(d.reject,d.reject>0)
            + selected(d.accept,d.accept>0) == refined(d),
        refined(d) == coarse(d) + extra(d),
{}
// At a history of equal total mass, the third category has the opposite
// of the sum of the two observed differences. For three outcomes the exact
// optimal test mass is the largest absolute difference of any one category.
pub open spec fn magnitude(x:int)->int { if x>=0 {x} else {-x} }
pub open spec fn larger(x:int,y:int)->int { if x>=y {x} else {y} }
pub proof fn valid_report_advantage(d:DecisionMass)
    requires d.absent+d.reject+d.accept==0,
    ensures refined(d)==larger(magnitude(d.accept),
        larger(magnitude(d.reject),magnitude(d.accept+d.reject))),
{}

// Entries are executions in a fixed stopped history. Repeated entries
// represent integer probability mass after taking a common denominator.
pub struct ReportCut { pub reads:Seq<ReadReturn>, pub report:Report }
pub open spec fn legal_cuts(input:Seq<u8>,cuts:Seq<ReportCut>)->bool {
    forall|i:int| 0<=i<cuts.len() ==> stream_returns(input,#[trigger] cuts[i].reads)
}

pub open spec fn visible_count(cuts:Seq<ReportCut>,value:Option<bool>)->int
    decreases cuts.len(),
{
    if cuts.len()==0 {0} else {
        let c=cuts.last();
        visible_count(cuts.drop_last(),value) +
            if owner_report(c.reads,c.report)==value {1int} else {0int}
    }
}

pub open spec fn terminal_count(cuts:Seq<ReportCut>,success:bool)->int
    decreases cuts.len(),
{
    if cuts.len()==0 {0} else {
        let c=cuts.last();
        let hit=if success {posted_eof(c.reads,c.report)} else {posted_failure(c.reads,c.report)};
        terminal_count(cuts.drop_last(),success) + if hit {1int} else {0int}
    }
}

proof fn count_reports(input:Seq<u8>,cuts:Seq<ReportCut>)
    requires enrolled_tokenizer(),input.len()<=prompt::INPUT_BYTES,vstd::utf8::valid_utf8(input),
        legal_cuts(input,cuts),
    ensures visible_count(cuts,Some(true))==terminal_count(cuts,true),
        visible_count(cuts,Some(false))==terminal_count(cuts,false),
        visible_count(cuts,None)+terminal_count(cuts,true)+terminal_count(cuts,false)==cuts.len(),
    decreases cuts.len(),
{
    if cuts.len()>0 {
        let p=cuts.drop_last();
        assert forall|j:int| 0<=j<p.len() implies stream_returns(input,#[trigger] p[j].reads) by {
            assert(p[j]==cuts[j]);
        }
        count_reports(input,p);
        assert(cuts.last()==cuts[cuts.len()-1]);
        enrolled_read_cut(input,cuts.last().reads);
    }
}

pub proof fn stopped_bounded_report_mass(input:Seq<u8>,a:Seq<ReportCut>,b:Seq<ReportCut>)
    requires enrolled_tokenizer(),input.len()<=prompt::INPUT_BYTES,vstd::utf8::valid_utf8(input),
        legal_cuts(input,a),legal_cuts(input,b),a.len()==b.len(),
    ensures ({
        let d=DecisionMass {
            absent:visible_count(a,None)-visible_count(b,None),
            reject:visible_count(a,Some(false))-visible_count(b,Some(false)),
            accept:visible_count(a,Some(true))-visible_count(b,Some(true)),
        };
        let eof=terminal_count(a,true)-terminal_count(b,true);
        let failure=terminal_count(a,false)-terminal_count(b,false);
        refined(d)==larger(magnitude(eof),larger(magnitude(failure),magnitude(eof+failure)))
    }),
{
    count_reports(input,a);
    count_reports(input,b);
    valid_report_advantage(DecisionMass {
        absent:visible_count(a,None)-visible_count(b,None),
        reject:visible_count(a,Some(false))-visible_count(b,Some(false)),
        accept:visible_count(a,Some(true))-visible_count(b,Some(true)),
    });
}
pub enum Score { Coarse, Extra, Refined }
pub open spec fn total(ds: Seq<DecisionMass>, kind: Score) -> int decreases ds.len() {
    if ds.len() == 0 { 0 } else {
        let d = ds.last();
        total(ds.drop_last(), kind) + match kind {
            Score::Coarse => coarse(d), Score::Extra => extra(d), Score::Refined => refined(d),
        }
    }
}
pub proof fn stopped_report_refinement(ds: Seq<DecisionMass>)
    ensures total(ds, Score::Refined) == total(ds, Score::Coarse) + total(ds, Score::Extra),
    decreases ds.len()
{
    if ds.len() > 0 {
        stopped_report_refinement(ds.drop_last());
        optimal_report_test(ds.last(),false,false,false);
    }
}
pub proof fn matched_invalid_history(d: DecisionMass)
    requires d.accept == 0, d.absent + d.reject == 0,
    ensures extra(d) == if d.absent >= 0 { d.absent } else { -d.absent },
{}

}

// Off the request path. The candidate is generated by the same Python
// function that the supervisor uses before accepting grants.
fn main() {
    use std::io::Read;
    let mut candidate=Vec::new();
    std::io::stdin().read_to_end(&mut candidate).unwrap();
    assert!(check_hello_request(&candidate));
    for offset in [0, 7, 11, 1051] {
        candidate[offset]^=1;
        assert!(!check_hello_request(&candidate));
        candidate[offset]^=1;
    }
}
