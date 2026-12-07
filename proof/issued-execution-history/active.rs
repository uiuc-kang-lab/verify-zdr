// Proof-only projection of the invariant of the existing returned lane.
// Placed inside endpoint::returned before its closing brace.
verus! {
pub proof fn active_guard<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor>(l:Lane<P,N,H,I,S,M>)
    requires l.valid(),l.active().is_some(),
    ensures l.active().unwrap().valid(),l.active().unwrap().ticket().head().owner()==l.owner(),l.cell().is_none(),
{}
}
