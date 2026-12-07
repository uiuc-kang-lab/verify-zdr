// Each step uses the same live handle. A separate setup authority supplied its
// claim and grant. Device continuations describe the covered native cases.
pub enum Device { Pending, LinuxError(u16), Canonical(Bytes) }

pub open spec fn covered(d: Device) -> bool {
    match d {
        Device::Pending => true,
        Device::LinuxError(e) => 1 <= e <= 4095,
        Device::Canonical(bytes) => bytes.len() <= 12262,
    }
}

pub open spec fn grant(c: Claim) -> IssueEvent {
    IssueEvent { claim: c, operation: Operation::Authorize(true) }
}

// The raw Document call emits no return event while the ioctl is outstanding.
pub open spec fn native_events(poison: bool, c: Claim, d: Device) -> Seq<IssueEvent> {
    let first = grant(c);
    let document = if poison { Some(None) } else {
        match d {
            Device::Pending => None,
            Device::LinuxError(_) => Some(None),
            Device::Canonical(bytes) => Some(Some(bytes)),
        }
    };
    match document {
        None => seq![first],
        Some(value) => seq![first, IssueEvent { claim: c, operation: Operation::Document(value) }],
    }
}

pub open spec fn answer(poison: bool, d: Device) -> Option<Return> {
    if poison { Some(Return::Missing) } else {
        match d {
            Device::Pending => None,
            Device::LinuxError(_) => Some(Return::Missing),
            Device::Canonical(bytes) => Some(if bytes.len() == 0 {
                Return::Malformed
            } else { Return::Evidence(bytes) }),
        }
    }
}

pub proof fn completed_issuer_projection<A>(setup: A, poison: bool, c: Claim, d: Device)
    requires covered(d), answer(poison,d).is_some(),
    ensures view(native_events(poison,c,d)) ==
        disclose::<A>()((),setup,Some(c),answer(poison,d).unwrap(),()).1,
        !(answer(poison,d).unwrap() is Denied),
{
    let raw = native_events(poison,c,d);
    let out = disclose::<A>()((),setup,Some(c),answer(poison,d).unwrap(),()).1;
    assert(view(raw) =~= out);
}

pub type Round = (Claim,Device);

pub open spec fn observed(poison: bool, xs: Seq<Round>) -> Seq<VisibleEvent>
    decreases xs.len(),
{
    if xs.len() == 0 { Seq::empty() } else {
        let (c,d) = xs[0];
        let now = view(native_events(poison,c,d));
        if !poison && d is Pending { now } else {
            now + observed(poison || d is LinuxError,xs.skip(1))
        }
    }
}

pub proof fn stopped_before_return<A>(setup: A, c: Claim, later: Seq<Round>, completion: Return)
    requires !(completion is Denied),
    ensures
        answer(false,Device::Pending).is_none(),
        observed(false,seq![(c,Device::Pending)] + later) == seq![visible(grant(c))],
        disclose::<A>()((),setup,Some(c),completion,()).1.take(1) ==
            observed(false,seq![(c,Device::Pending)] + later),
        disclose::<A>()((),setup,Some(c),completion,()).1.len() == 2,
{
    assert(view(seq![grant(c)]) =~= seq![visible(grant(c))]);
    assert(disclose::<A>()((),setup,Some(c),completion,()).1.take(1) =~= seq![visible(grant(c))]);
}

pub open spec fn ideal_missing<A>(setup: A, xs: Seq<Round>) -> Seq<VisibleEvent>
    decreases xs.len(),
{
    if xs.len() == 0 { Seq::empty() } else {
        disclose::<A>()((),setup,Some(xs[0].0),Return::Missing,()).1 + ideal_missing(setup,xs.skip(1))
    }
}

// At any reached error, every later granted evidence call on the same poisoned
// provider returns Missing, for arbitrary future claims and device choices.
pub proof fn sticky_suffix<A>(setup: A, xs: Seq<Round>)
    ensures observed(true,xs) == ideal_missing(setup,xs),
    decreases xs.len(),
{
    if xs.len() > 0 {
        let (c,d) = xs[0];
        let out = disclose::<A>()((),setup,Some(c),Return::Missing,()).1;
        assert(view(native_events(true,c,d)) =~= out);
        sticky_suffix(setup,xs.skip(1));
    }
}

pub proof fn failure_suffix<A>(setup: A, c: Claim, errno: u16, later: Seq<Round>)
    requires 1 <= errno <= 4095,
    ensures observed(false,seq![(c,Device::LinuxError(errno))] + later) ==
        ideal_missing(setup,seq![(c,Device::LinuxError(errno))] + later),
{
    let xs = seq![(c,Device::LinuxError(errno))] + later;
    assert(xs.skip(1) =~= later);
    completed_issuer_projection(setup,false,c,Device::LinuxError(errno));
    sticky_suffix(setup,later);
}
