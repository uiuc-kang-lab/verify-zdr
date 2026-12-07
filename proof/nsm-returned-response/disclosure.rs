// A returned native Result has the issuer's vector capacity or its Err niche.
// The payload field is deliberately arbitrary on Err.
pub struct NativeResult {
    pub capacity: u64,
    pub bytes: Bytes,
}

pub open spec fn journal(c: Claim, returned: Option<NativeResult>) -> Seq<IssueEvent> {
    match returned {
        None => seq![grant(c)],
        Some(r) => {
            let result = if r.capacity == u64::MAX { None } else { Some(r.bytes) };
            seq![grant(c), IssueEvent { claim:c, operation:Operation::Document(result) }]
        }
    }
}

pub proof fn returned_error_disclosure<A>(setup: A, c: Claim, ignored: Bytes)
    ensures view(journal(c,Some(NativeResult { capacity:u64::MAX,bytes:ignored }))) ==
        disclose::<A>()((),setup,Some(c),Return::Missing,()).1,
{
    let raw = journal(c,Some(NativeResult { capacity:u64::MAX,bytes:ignored }));
    assert(view(raw) =~= disclose::<A>()((),setup,Some(c),Return::Missing,()).1);
}

// This compares the end of the ioctl's iovec with the nested document length.
// The zero-length successful Attestation Vec has capacity 0. The zero-length
// returned iovec reaches the issuer's Err niche after the decoder rejects EOF.
pub proof fn empty_response_document_and_pending<A>(setup: A, c: Claim, ignored: Bytes)
    ensures ({
        let eof = view(journal(c,Some(NativeResult { capacity:u64::MAX,bytes:ignored })));
        let empty_doc = view(journal(c,Some(NativeResult { capacity:0,bytes:Seq::empty() })));
        let pending = view(journal(c,None));
        &&& eof == disclose::<A>()((),setup,Some(c),Return::Missing,()).1
        &&& empty_doc == disclose::<A>()((),setup,Some(c),Return::Malformed,()).1
        &&& eof != empty_doc && eof != pending && empty_doc != pending
        &&& eof.take(1) == pending && empty_doc.take(1) == pending
    }),
{
    let eof = view(journal(c,Some(NativeResult { capacity:u64::MAX,bytes:ignored })));
    let empty_doc = view(journal(c,Some(NativeResult { capacity:0,bytes:Seq::empty() })));
    let pending = view(journal(c,None));
    returned_error_disclosure(setup,c,ignored);
    assert(empty_doc =~= disclose::<A>()((),setup,Some(c),Return::Malformed,()).1);
    assert(eof[1].op is Unavailable && empty_doc[1].op is Malformed);
    assert(eof.take(1) =~= pending && empty_doc.take(1) =~= pending);
}

// This result applies to the same handle once the native return has set poison.
// Later grants and their claims may depend on the earlier public events.
pub proof fn returned_error_and_sticky_handle<A>(
    setup: A, c: Claim, ignored: Bytes, later: Seq<Round>,
)
    ensures view(journal(c,Some(NativeResult { capacity:u64::MAX,bytes:ignored }))) +
        observed(true,later) ==
        disclose::<A>()((),setup,Some(c),Return::Missing,()).1 + ideal_missing(setup,later),
{
    returned_error_disclosure(setup,c,ignored);
    sticky_suffix(setup,later);
}
