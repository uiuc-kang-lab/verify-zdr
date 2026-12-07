verus! {
pub(crate) proof fn views<S:Raw,M:Monitor>(p:Session<S,M>)
    ensures p.writer().observed()==p.observed(),p.recorder().events()==p.events(),
{}
}
