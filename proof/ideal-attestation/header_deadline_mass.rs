// Appended to the checked application frame and public response header.
pub mod header_deadline {
use super::*;
use header_law::{Law, expectation, weight};

verus! {
pub struct Bin {
    pub bytes: Vec<u8>,
    pub weight: u64,
}

pub open spec fn due(w: FrameWrite, end: int) -> Seq<u8> {
    w.wire().subrange(w.cursor() as int, end)
}

// Every row is at the same addressed public observation and positive write cut.
// The addressing and the rest of the public history belong to the caller.
pub open spec fn at_cut(w: FrameWrite, prefix: Seq<u8>, end: int) -> bool {
    w.valid() && w.phase() == Phase::Response && w.state() == WriteStatus::Pending
        && w.prefix() == prefix && w.cursor() == prefix.len() && w.cursor() < end <= 4
}

pub fn accept_with_limit(w: &mut FrameWrite, count: usize, cap: u32) -> (bytes: &[u8])
    requires old(w).valid(), old(w).phase() == Phase::Response,
        old(w).state() == WriteStatus::Pending, 0 < count, old(w).cursor() + count <= 4,
        cap <= RESPONSE_BODY, old(w).wire().skip(4).len() <= 26 + cap,
    ensures bytes@ == due(*old(w), (old(w).cursor() + count) as int),
        bytes.len() == count, final(w).prefix() == old(w).prefix() + bytes@,
        final(w).cursor() <= forced_bytes(cap) ==> bytes@ ==
            response_word(0).subrange(old(w).cursor() as int, final(w).cursor() as int),
{
    proof {
        let end = (w.cursor() + count) as usize;
        if end <= forced_bytes(cap) {
            let at_end = FrameWrite { phase: w.phase, bytes: w.bytes, sent: end, stopped: false };
            assert(at_end.valid());
            at_end.fixed_response_header(cap);
            assert(due(*w,end as int) =~= at_end.prefix().subrange(w.cursor() as int,end as int));
        }
    }
    w.advance(Transfer::Progress(count))
}

pub struct Attempt {
    pub writer: FrameWrite,
    pub accepted: usize,
}

pub struct Domain {
    pub prefix: Seq<u8>,
    pub cap: u32,
}

impl Domain {
    pub open spec fn permits(self, action: Option<Seq<u8>>) -> bool {
        match action {
            None => true,
            Some(bytes) => exists|body:u32| body <= self.cap
                && self.prefix == #[trigger] response_word(body).take(self.prefix.len() as int)
                && bytes == response_word(body).skip(self.prefix.len() as int),
        }
    }

    pub open spec fn contains(self, a: Attempt) -> bool {
        self.cap <= RESPONSE_BODY && a.writer.wire().skip(4).len() <= 26 + self.cap
            && at_cut(a.writer,self.prefix,(a.writer.cursor() + a.accepted) as int)
    }
}

pub open spec fn matches(a: Attempt, action: Option<Seq<u8>>) -> bool {
    match action {
        None => false,
        Some(bytes) => bytes.len() >= a.accepted && bytes.take(a.accepted as int)
            == due(a.writer,(a.writer.cursor()+a.accepted) as int),
    }
}

pub open spec fn hit(rows: Law<Attempt>, action: Option<Seq<u8>>) -> nat {
    expectation(rows, |w: Attempt| if matches(w,action) { 1nat } else { 0nat })
}

pub open spec fn miss(rows: Law<Attempt>, action: Option<Seq<u8>>) -> nat {
    expectation(rows, |w: Attempt| if matches(w,action) { 0nat } else { 1nat })
}

proof fn partition(rows: Law<Attempt>, action: Option<Seq<u8>>)
    ensures hit(rows,action) + miss(rows,action) == weight(rows),
        action.is_none() ==> hit(rows,action) == 0,
    decreases rows.len(),
{
    if rows.len() > 0 {
        partition(rows.drop_last(), action);
        if matches(rows.last().0,action) { } else { }
    }
}

// Each score counts all accepted prefixes matched by a whole legal offer.
// A permitted offer omitted from this public table must score zero.
pub open spec fn calibrated(rows: Law<Attempt>, domain: Domain, bins: Seq<Bin>) -> bool {
    &&& forall|i: int| 0 <= i < bins.len() ==>
        domain.permits(Some(bins[i].bytes@)) && #[trigger] bins[i].weight == hit(rows,Some(bins[i].bytes@))
    &&& forall|s: Seq<u8>| domain.permits(Some(s)) && #[trigger] hit(rows,Some(s)) > 0 ==>
        exists|i: int| 0 <= i < bins.len() && #[trigger] bins[i].bytes@ == s
}

pub open spec fn selected(bins: Seq<Bin>, action: Option<Seq<u8>>) -> bool {
    match action {
        None => bins.len() == 0,
        Some(s) => exists|i: int| 0 <= i < bins.len() && #[trigger] bins[i].bytes@ == s
            && forall|j: int| 0 <= j < bins.len() ==> #[trigger] bins[j].weight <= bins[i].weight,
    }
}

proof fn select_at(bins: Seq<Bin>, index: int)
    requires 0 <= index < bins.len(),
        forall|j: int| 0 <= j < bins.len() ==> #[trigger] bins[j].weight <= bins[index].weight,
    ensures selected(bins,Some(bins[index].bytes@)),
{
    let candidate = |j:int| 0 <= j < bins.len() && bins[j].bytes@ == bins[index].bytes@
        && (forall|k:int| 0 <= k < bins.len() ==> #[trigger] bins[k].weight <= bins[j].weight);
    assert(candidate(index));
    assert(exists|j:int| #[trigger] candidate(j));
}

// Only the public table is available here. Equal weights retain the first bin.
pub fn publish(bins: &[Bin]) -> (answer: Option<&[u8]>)
    ensures selected(bins@, match answer { Some(b) => Some(b@), None => None }),
{
    if bins.len() == 0 { return None; }
    let mut best = 0usize;
    let mut i = 1usize;
    while i < bins.len()
        invariant 0 <= best < i <= bins.len(),
            forall|j: int| 0 <= j < i ==> #[trigger] bins@[j].weight <= bins@[best as int].weight,
        decreases bins.len() - i,
    {
        if bins[i].weight > bins[best].weight { best = i; }
        i += 1;
    }
    proof { select_at(bins@,best as int); }
    Some(bins[best].bytes.as_slice())
}

proof fn greatest(rows: Law<Attempt>, domain: Domain, bins: Seq<Bin>,
    winner: Option<Seq<u8>>, action: Option<Seq<u8>>)
    requires calibrated(rows,domain,bins), selected(bins,winner),
        domain.permits(action),
    ensures hit(rows,action) <= hit(rows,winner),
{
    partition(rows,action);
    if let Some(s) = action {
        if hit(rows,Some(s)) > 0 {
            let i = choose|i:int| 0 <= i < bins.len() && #[trigger] bins[i].bytes@ == s;
            if let Some(choice) = winner {
                let j = choose|j:int| 0 <= j < bins.len() && #[trigger] bins[j].bytes@ == choice
                    && forall|k:int| 0 <= k < bins.len() ==> #[trigger] bins[k].weight <= bins[j].weight;
                assert(bins[i].weight <= bins[j].weight);
            }
        }
    }
}

// The random action has the same law for all source writers in this public group.
// Waiting is None and therefore misses any due, positive transfer.
pub proof fn optimal<X>(rows: Law<Attempt>, domain: Domain, bins: Seq<Bin>,
    winner: Option<Seq<u8>>, coins: Law<X>, action: spec_fn(X)->Option<Seq<u8>>)
    requires forall|i:int| 0 <= i < rows.len() ==> domain.contains(#[trigger] rows[i].0),
        forall|x:X| domain.permits(#[trigger] action(x)),
        calibrated(rows,domain,bins), selected(bins,winner),
    ensures miss(rows,winner) + hit(rows,winner) == weight(rows),
        weight(coins) * miss(rows,winner)
            <= expectation(coins, |x:X| miss(rows,action(x))),
        expectation(coins, |_:X| miss(rows,winner)) == weight(coins) * miss(rows,winner),
    decreases coins.len(),
{
    partition(rows,winner);
    header_law::constant(coins, |_:X| miss(rows,winner), miss(rows,winner));
    if coins.len() > 0 {
        let earlier = coins.drop_last();
        let (x,w) = coins.last();
        optimal(rows,domain,bins,winner,earlier,action);
        greatest(rows,domain,bins,winner,action(x));
        partition(rows,action(x));
        assert(weight(coins)*miss(rows,winner) <= weight(earlier)*miss(rows,winner)
            + w*miss(rows,action(x))) by(nonlinear_arith)
            requires weight(coins) == weight(earlier)+w, miss(rows,winner) <= miss(rows,action(x));
    }
}

#[verifier::reject_recursive_types(H)]
#[verifier::reject_recursive_types(X)]
pub struct PublicLaw<H,X> {
    pub writers: spec_fn(H)->Law<Attempt>,
    pub domain: spec_fn(H)->Domain,
    pub bins: spec_fn(H)->Seq<Bin>,
    pub choice: spec_fn(H)->Option<Seq<u8>>,
    pub coins: spec_fn(H)->Law<X>,
}

impl<H,X> PublicLaw<H,X> {
    pub open spec fn valid(self,h:H) -> bool {
        let rows = (self.writers)(h);
        let bins = (self.bins)(h);
        let domain = (self.domain)(h);
        &&& forall|i:int| 0 <= i < rows.len() ==> domain.contains(#[trigger] rows[i].0)
        &&& calibrated(rows,domain,bins) && selected(bins,(self.choice)(h))
    }
    pub open spec fn least(self,h:H) -> nat {
        weight((self.coins)(h)) * miss((self.writers)(h),(self.choice)(h))
    }
    pub open spec fn loss(self,h:H,policy:spec_fn(H,X)->Option<Seq<u8>>) -> nat {
        expectation((self.coins)(h), |x:X| miss((self.writers)(h),policy(h,x)))
    }
}

// Each h indexes the allowed public past. The next acknowledgement is in the source law.
// These are integer masses. Per-group source and coin weights remain in the total.
pub proof fn across_histories<H,X>(groups:Law<H>, law:PublicLaw<H,X>, policy:spec_fn(H,X)->Option<Seq<u8>>)
    requires forall|i:int| 0 <= i < groups.len() ==> law.valid(#[trigger] groups[i].0),
        forall|h:H,x:X| (law.domain)(h).permits(#[trigger] policy(h,x)),
    ensures expectation(groups,|h:H| law.least(h)) <= expectation(groups,|h:H| law.loss(h,policy)),
        expectation(groups,|h:H| law.least(h)) ==
            expectation(groups,|h:H| law.loss(h,|key:H,_:X| (law.choice)(key))),
    decreases groups.len(),
{
    if groups.len() > 0 {
        let (h,w) = groups.last();
        across_histories(groups.drop_last(),law,policy);
        optimal((law.writers)(h),(law.domain)(h),(law.bins)(h),
            (law.choice)(h),(law.coins)(h),|x:X| policy(h,x));
        let rows = (law.writers)(h);
        let coins = (law.coins)(h);
        let choice = (law.choice)(h);
        let on_coins = |x:X| policy(h,x);
        header_law::agree(coins,|x:X| miss(rows,on_coins(x)), |x:X| miss(rows,policy(h,x)));
        let best = |key:H,_:X| (law.choice)(key);
        header_law::constant(coins, |x:X| miss(rows,best(h,x)), miss(rows,choice));
        assert(law.least(h) == law.loss(h,best));
        assert(w*law.least(h) <= w*law.loss(h,policy)) by(nonlinear_arith)
            requires law.least(h) <= law.loss(h,policy);
    }
}

}
include!("header_deadline_profile.rs");
}
