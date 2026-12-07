// Each helper's sole executable expression is the unchanged call to the original backend.
verus! {
fn invoke_first<G:HandshakeOracle>(g:&mut G,call:Call,Ghost(cut):Ghost<crate::pending::Open>) -> (a:Option<FirstFlight>)
    requires cut.qualified(),cut.current==call,call.channel==Input::InitiatorFirst,
    ensures final(g).exchanges()==old(g).exchanges(), final(g).applications()==old(g).applications(),
        final(g).outputs()==match a {Some(f)=>old(g).outputs().push((call,f)),None=>old(g).outputs()},
{ g.first(call) }

fn invoke_responder<G:HandshakeOracle>(g:&mut G,call:Call,peer:FirstFlight,Ghost(cut):Ghost<crate::pending::Open>) -> (a:Option<G::Reply>)
    requires cut.qualified(),cut.current==call,call.channel==Input::ResponderFlight,
    ensures final(g).outputs()==old(g).outputs(), final(g).applications()==old(g).applications(),
        final(g).exchanges()==old(g).exchanges().push((call,peer,a)),
{ g.respond(call,peer) }

fn invoke_application<G:TrafficOracle>(g:&mut G,call:Call,input:In,Ghost(cut):Ghost<crate::pending::Open>) -> (a:Out)
    requires cut.qualified(),cut.current==call,call.channel==input.channel_spec(),
    ensures final(g).exchanges()==old(g).exchanges(), final(g).outputs()==old(g).outputs(),
        final(g).applications()==old(g).applications().push((call,input,a)), a.allowed(call.channel),
{ g.apply(call,input) }
}
