//! Recipient probes after a bounded atomic pipe publication by the mailbox CLI.
use vstd::prelude::*;
#[path = "mailbox_owner.rs"]
pub(crate) mod owner;
#[path = "private_pipe_poll.rs"]
mod pipe;

verus! {
pub enum Probe { Read(nat), Count, Poll }
pub enum Reply { Bytes(Seq<u8>), Again, Eof, Error(int), Count(nat), Poll(bool, bool) }

// Snapshot at the actual probe, with no competing reader or other payload.
// closed means that every write descriptor has closed. Appended refers
// to kernel publication, which can precede the writer's observed return.
pub struct Snapshot {
    pub owner: Seq<owner::EpochStep>,
    pub appended: bool,
    pub closed: bool,
}

pub open spec fn legal(s: Snapshot, pos: nat, body: Seq<u8>) -> bool {
    &&& body.len() <= 1024
    &&& pos <= body.len()
    &&& pos > 0 ==> s.appended
    &&& s.appended ==> owner::epoch(s.owner).selected.is_some()
}

pub open spec fn probe(s: Snapshot, pos: nat, body: Seq<u8>, q: Probe) -> Reply {
    let n = if s.appended { (body.len() - pos) as nat } else { 0 };
    match q {
        Probe::Count => Reply::Count(n),
        Probe::Poll => Reply::Poll(n > 0, s.closed),
        Probe::Read(cap) if cap == 0 || n > 0 =>
            Reply::Bytes(pipe::read(body,pos,cap,s.appended)),
        Probe::Read(_) if s.closed => Reply::Eof,
        Probe::Read(_) => Reply::Again,
    }
}

// Exact first differing probe at a common byte cursor for the same genuine
// text. The read case models an ordinary nonblocking return; clock samples,
// interruptions and other errors belong to the rest of the observed view.
pub open spec fn differs(a: Snapshot, b: Snapshot, pos: nat, body: Seq<u8>, q: Probe) -> bool {
    let unequal_data = pos < body.len() && a.appended != b.appended;
    let empty = pos == body.len() || (!a.appended && !b.appended);
    match q {
        Probe::Count => unequal_data,
        Probe::Poll => unequal_data || a.closed != b.closed,
        Probe::Read(cap) => cap > 0 && (unequal_data || (empty && a.closed != b.closed)),
    }
}

pub proof fn same_body_probe_difference(a: Snapshot, b: Snapshot, pos: nat, body: Seq<u8>, q: Probe)
    requires pos<=body.len(),
    ensures (probe(a,pos,body,q)!=probe(b,pos,body,q))==differs(a,b,pos,body,q),
{
    if let Probe::Read(cap) = q {
        if cap == 0 || pos == body.len() {
            assert(pipe::read(body,pos,cap,true) =~= Seq::<u8>::empty());
        }
    }
}
pub proof fn exact_probe(a: Snapshot, b: Snapshot, pos: nat, body: Seq<u8>, q: Probe)
    requires legal(a,pos,body), legal(b,pos,body),
    ensures (probe(a,pos,body,q) != probe(b,pos,body,q)) == differs(a,b,pos,body,q),
            a.appended ==> owner::replay_selection(owner::epoch(a.owner).observations).1,
            b.appended ==> owner::replay_selection(owner::epoch(b.owner).observations).1,
{
    owner::selection_at_stop(a.owner);
    owner::selection_at_stop(b.owner);
    same_body_probe_difference(a,b,pos,body,q);
}
// H contains exactly the external metadata visible at this step, including
// any timestamps, intervening host events and return status the observer sees.
// A pending call has no recipient reply. An interruption or terminal error
// consumes no bytes. Short successful reads use the actual transfer limit.
pub enum Return { Pending, Error(int), Ordinary(nat) }
pub struct Step<H> { pub metadata: H, pub result: Return, pub pipe: Snapshot }
pub type Row<H> = (H, Option<Reply>);
pub type History<H> = Seq<Row<H>>;
pub type Reader<H> = spec_fn(History<H>) -> Option<Probe>;
pub type Driver<H> = spec_fn(History<H>) -> Step<H>;

pub open spec fn effective(q: Probe, limit: nat) -> Probe {
    match q {
        Probe::Read(n) if limit < n => Probe::Read(limit),
        _ => q,
    }
}

pub open spec fn row<H>(s: Step<H>, pos: nat, body: Seq<u8>, q: Probe) -> Row<H> {
    (s.metadata, match s.result {
        Return::Pending => None,
        // Would-block is indistinguishable from the ordinary empty-open reply.
        Return::Error(e) if e == 11 => Some(Reply::Again),
        Return::Error(e) => Some(Reply::Error(e)),
        Return::Ordinary(n) => Some(probe(s.pipe,pos,body,effective(q,n))),
    })
}

pub open spec fn valid_step<H>(s: Step<H>, pos: nat, body: Seq<u8>, q: Probe) -> bool {
    match s.result {
        Return::Ordinary(n) => legal(s.pipe,pos,body) &&
            (match q { Probe::Read(k) => k == 0 || n > 0, _ => true }),
        Return::Error(e) => e > 0,
        Return::Pending => true,
    }
}

pub open spec fn observed_difference<H>(a: Step<H>, b: Step<H>, pos: nat, body: Seq<u8>, q: Probe) -> bool {
    a.metadata != b.metadata || match (a.result, b.result) {
        (Return::Ordinary(m),Return::Ordinary(n)) => {
            let left = effective(q,m);
            let right = effective(q,n);
            if left == right { differs(a.pipe,b.pipe,pos,body,left) } else {
                // Shared cursor and text. Even different short-read limits
                // can yield the same bytes when the remaining suffix fits.
                let x = probe(a.pipe,pos,body,left);
                let y = probe(b.pipe,pos,body,right);
                match (x,y) {
                    (Reply::Bytes(u),Reply::Bytes(v)) => u.len() != v.len(),
                    _ => x != y,
                }
            }
        },
        _ => row(a,pos,body,q).1 != row(b,pos,body,q).1,
    }
}

pub proof fn observed_at_cursor<H>(a: Step<H>, b: Step<H>, pos: nat, body: Seq<u8>, q: Probe)
    requires (a.result is Ordinary && b.result is Ordinary) ==> pos<=body.len(),
    ensures (row(a,pos,body,q) != row(b,pos,body,q)) == observed_difference(a,b,pos,body,q),
{
    if let (Return::Ordinary(m),Return::Ordinary(n)) = (a.result,b.result) {
        let l = effective(q,m);
        let r = effective(q,n);
        if l == r { same_body_probe_difference(a.pipe,b.pipe,pos,body,l); }
        else if let (Probe::Read(k), Probe::Read(j)) = (l,r) {
            let x = pipe::read(body,pos,k,a.pipe.appended);
            let y = pipe::read(body,pos,j,b.pipe.appended);
            if x.len() == y.len() {
                assert(x =~= y);
            }
        }
    }
}

pub proof fn observed_probe<H>(a: Step<H>, b: Step<H>, pos: nat, body: Seq<u8>, q: Probe)
    requires valid_step(a,pos,body,q), valid_step(b,pos,body,q),
    ensures (row(a,pos,body,q) != row(b,pos,body,q)) == observed_difference(a,b,pos,body,q),
{
    observed_at_cursor(a,b,pos,body,q);
}

pub open spec fn consumed(r: Option<Reply>) -> nat {
    match r { Some(Reply::Bytes(data)) => data.len(), _ => 0 }
}

pub open spec fn transcript<H>(h: History<H>, pos: nat, body: Seq<u8>, fuel: nat,
                           reader: Reader<H>, arm: Driver<H>) -> History<H> decreases fuel {
    if fuel == 0 || reader(h).is_none() { Seq::empty() } else {
        let r = row(arm(h), pos, body, reader(h).unwrap());
        seq![r] + transcript(h.push(r), pos+consumed(r.1), body, (fuel-1) as nat, reader, arm)
    }
}

// Stop checking after the first unequal reply. The two policies can take
// entirely different actions after that point. Snapshot legality is needed
// only along the common prefix through the first mismatch.
pub open spec fn common_legal<H>(h: History<H>, pos: nat, body: Seq<u8>, fuel: nat,
                              reader: Reader<H>, a: Driver<H>, b: Driver<H>) -> bool decreases fuel {
    if fuel == 0 || reader(h).is_none() { true } else {
        let q = reader(h).unwrap();
        let r = row(a(h),pos,body,q);
        valid_step(a(h),pos,body,q) && valid_step(b(h),pos,body,q) &&
            (r == row(b(h),pos,body,q) ==>
                common_legal(h.push(r),pos+consumed(r.1),body,(fuel-1) as nat,reader,a,b))
    }
}

pub open spec fn sampled<H>(h: History<H>, pos: nat, body: Seq<u8>, fuel: nat,
                         reader: Reader<H>, a: Driver<H>, b: Driver<H>) -> bool decreases fuel {
    if fuel == 0 || reader(h).is_none() { false } else {
        let q = reader(h).unwrap();
        let r = row(a(h),pos,body,q);
        observed_difference(a(h),b(h),pos,body,q) ||
            sampled(h.push(r),pos+consumed(r.1),body,(fuel-1) as nat,reader,a,b)
    }
}

pub proof fn stopped_reader<H>(h: History<H>, pos: nat, body: Seq<u8>, fuel: nat,
                            reader: Reader<H>, a: Driver<H>, b: Driver<H>)
    requires common_legal(h,pos,body,fuel,reader,a,b),
    ensures (transcript(h,pos,body,fuel,reader,a) != transcript(h,pos,body,fuel,reader,b))
                == sampled(h,pos,body,fuel,reader,a,b),
    decreases fuel
{
    if fuel > 0 && reader(h).is_some() {
        let q = reader(h).unwrap();
        observed_probe(a(h),b(h),pos,body,q);
        let r = row(a(h),pos,body,q);
        let s = row(b(h),pos,body,q);
        let left = transcript(h,pos,body,fuel,reader,a);
        let right = transcript(h,pos,body,fuel,reader,b);
        assert(left[0] == r && right[0] == s);
        if r == s {
            let i = pos+consumed(r.1);
            stopped_reader(h.push(r),i,body,(fuel-1) as nat,reader,a,b);
            assert(left.drop_first() =~= transcript(h.push(r),i,body,(fuel-1) as nat,reader,a));
            assert(right.drop_first() =~= transcript(h.push(r),i,body,(fuel-1) as nat,reader,b));
        }
    }
}

pub proof fn stopped_at_cursor<H>(h: History<H>, pos: nat, body: Seq<u8>, fuel: nat,
                            reader: Reader<H>, a: Driver<H>, b: Driver<H>)
    requires pos<=body.len(),
    ensures (transcript(h,pos,body,fuel,reader,a) != transcript(h,pos,body,fuel,reader,b))
                == sampled(h,pos,body,fuel,reader,a,b),
    decreases fuel
{
    if fuel > 0 && reader(h).is_some() {
        let q = reader(h).unwrap();
        observed_at_cursor(a(h),b(h),pos,body,q);
        let r = row(a(h),pos,body,q);
        let s = row(b(h),pos,body,q);
        let left = transcript(h,pos,body,fuel,reader,a);
        let right = transcript(h,pos,body,fuel,reader,b);
        assert(left[0] == r && right[0] == s);
        if r == s {
            let i = pos+consumed(r.1);
            if let Return::Ordinary(limit)=a(h).result {
                if let Probe::Read(cap)=effective(q,limit) {
                    assert(pipe::read(body,pos,cap,a(h).pipe.appended).len()<=body.len()-pos);
                }
            }
            assert(i<=body.len());
            stopped_at_cursor(h.push(r),i,body,(fuel-1) as nat,reader,a,b);
            assert(left.drop_first() =~= transcript(h.push(r),i,body,(fuel-1) as nat,reader,a));
            assert(right.drop_first() =~= transcript(h.push(r),i,body,(fuel-1) as nat,reader,b));
        }
    }
}

// Each weighted pair supplies both execution drivers for the same bounded
// input. Their metadata, errors, admission and scheduling can be arbitrarily
// correlated. To use this as a deployment bound, the two weighted marginals
// must be the original execution laws for the reader being tested.
#[verifier::reject_recursive_types(H)]
pub struct Pair<H> { pub mass: nat, pub body: Seq<u8>, pub left: Driver<H>, pub right: Driver<H> }
pub struct Mass { pub left_yes: nat, pub right_yes: nat, pub disagreement: nat, pub total: nat }
pub type Test<H> = spec_fn(History<H>) -> bool;

pub open spec fn tally<H>(pairs: Seq<Pair<H>>, reader: Reader<H>, fuel: nat, test: Test<H>)
    -> Mass decreases pairs.len()
{
    if pairs.len() == 0 { Mass { left_yes:0, right_yes:0, disagreement:0, total:0 } } else {
        let m = tally(pairs.drop_last(),reader,fuel,test);
        let p = pairs.last();
        let h = Seq::empty();
        Mass {
            left_yes: m.left_yes + if test(transcript(h,0,p.body,fuel,reader,p.left)) { p.mass } else { 0 },
            right_yes: m.right_yes + if test(transcript(h,0,p.body,fuel,reader,p.right)) { p.mass } else { 0 },
            disagreement: m.disagreement + if sampled(h,0,p.body,fuel,reader,p.left,p.right) { p.mass } else { 0 },
            total: m.total + p.mass,
        }
    }
}

pub proof fn test_bound<H>(pairs: Seq<Pair<H>>, reader: Reader<H>, fuel: nat, test: Test<H>)
    requires forall|i:int| 0 <= i < pairs.len() ==> (#[trigger] pairs[i]).mass > 0 ==>
        common_legal(Seq::empty(),0,pairs[i].body,fuel,reader,pairs[i].left,pairs[i].right),
    ensures ({
        let m = tally(pairs,reader,fuel,test);
        &&& m.left_yes <= m.right_yes + m.disagreement
        &&& m.right_yes <= m.left_yes + m.disagreement
        &&& m.disagreement <= m.total
    }),
    decreases pairs.len()
{
    if pairs.len() > 0 {
        let pre = pairs.drop_last();
        assert forall|i:int| 0 <= i < pre.len() implies #[trigger] pre[i] == pairs[i] by {};
        test_bound(pre,reader,fuel,test);
        let p = pairs.last();
        if p.mass > 0 {
            assert(p == pairs[pairs.len()-1]);
            stopped_reader(Seq::empty(),0,p.body,fuel,reader,p.left,p.right);
        }
    }
}

// Sharpness over this model. All recipient calls stay pending and both
// arms have the same empty pipe. A single observed timestamp suffices to
// distinguish exactly the mass on which the clocks differ.
pub proof fn timing_witness(shared: nat, skewed: nat)
    -> (w: (Seq<Pair<nat>>, Reader<nat>, Test<nat>))
    ensures ({
        let m = tally(w.0,w.1,1,w.2);
        &&& m.left_yes == 0 && m.right_yes == skewed
        &&& m.disagreement == skewed && m.total == shared + skewed
        &&& forall|i:int| 0 <= i < w.0.len() ==> common_legal(Seq::empty(),0,
            (#[trigger] w.0[i]).body,1,w.1,w.0[i].left,w.0[i].right)
    }),
{
    let pipe = Snapshot { owner: Seq::empty(), appended:false, closed:false };
    let early: Driver<nat> = |_:History<nat>| Step { metadata:10nat, result:Return::Pending, pipe };
    let late: Driver<nat> = |_:History<nat>| Step { metadata:11nat, result:Return::Pending, pipe };
    let reader: Reader<nat> = |_:History<nat>| Some(Probe::Count);
    let test: Test<nat> = |h:History<nat>| h.len() > 0 && h[0].0 == 11;
    let same = Pair { mass:shared, body:Seq::empty(), left:early, right:early };
    let different = Pair { mass:skewed, body:Seq::empty(), left:early, right:late };
    let rows = seq![same, different];
    assert(rows.drop_last() =~= seq![same]);
    assert(rows.drop_last().drop_last() =~= Seq::<Pair<nat>>::empty());
    reveal_with_fuel(tally,3);
    reveal_with_fuel(transcript,2);
    reveal_with_fuel(sampled,2);
    let m = tally(rows,reader,1,test);
    assert(m.left_yes == 0 && m.right_yes == skewed && m.disagreement == skewed && m.total == shared+skewed);
    reveal_with_fuel(common_legal,2);
    assert forall|i:int| 0 <= i < rows.len() implies common_legal(Seq::empty(),0,
        (#[trigger] rows[i]).body,1,reader,rows[i].left,rows[i].right) by {
        assert(i == 0 || i == 1);
    }
    (rows,reader,test)
}

}
