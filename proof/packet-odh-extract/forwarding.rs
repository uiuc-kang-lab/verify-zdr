use vstd::prelude::*;
use crate::{experiment::*,reduction::Fresh};
verus! {
pub struct Replay {pub raw:State,pub primitive:State}
pub open spec fn primitive(g:PublicGame)->PublicGame {
    PublicGame{names:g.names,eq:g.eq,mode:Mode::Primitive,t:g.t,s:g.s}
}
pub open spec fn forward(g:PublicGame,q:Command)->Command {
    match g.classify(q) {Route::Target(s)=>Command::Target(s),_=>q}
}
pub open spec fn match_state(g:PublicGame,z:Replay)->bool {
    &&& g.valid(z.raw)
    &&& primitive(g).valid(z.primitive)
    &&& z.primitive.targets==z.raw.targets
    &&& z.primitive.cache==z.raw.cache
    &&& z.primitive.sides==z.raw.evaluated
    &&& z.primitive.evaluated==z.raw.evaluated
    &&& z.primitive.view.len()==z.raw.view.len()
}
/// Forward one legal command to the filtered primitive. Reattach the original
/// request tag to the actual returned reply for the next public strategy step.
pub open spec fn call(g:PublicGame,z:Replay,q:Command,f:Fresh,side:SidePort)->Replay {
    let w=primitive(g).step(z.primitive,forward(g,q),f,side);
    Replay{raw:State{view:z.raw.view.push((q,w.view.last().1)),cache:w.cache,targets:w.targets,
                     sides:z.raw.sides+if q is Side {1nat}else{0nat},evaluated:w.evaluated},primitive:w}
}
pub proof fn one(g:PublicGame,z:Replay,q:Command,f:Fresh,side:SidePort)
    requires g.mode==Mode::RouteEquivalent,match_state(g,z),g.allowed(z.raw,q),
    ensures primitive(g).allowed(z.primitive,forward(g,q)),match_state(g,call(g,z,q,f,side)),
        call(g,z,q,f,side).raw==g.step(z.raw,q,f,side),
{
    let i=primitive(g);let t=forward(g,q);
    match q {Command::Target(_)=>{},Command::Side(l,_,_)=>{match l {Lane::A=>{},Lane::B=>{}}}}
    assert(i.classify(t)==g.classify(q));
    assert(i.allowed(z.primitive,t));i.progress(z.primitive,t,f,side);g.progress(z.raw,q,f,side);
}
pub open spec fn driver(g:PublicGame,p:Policy,z:Replay,f:Fresh,side:SidePort,n:nat)->Replay decreases n {
    if n==0 {z} else {match p(g.names,z.raw.view) {
        None=>z,Some(q)=>if g.allowed(z.raw,q) && primitive(g).allowed(z.primitive,forward(g,q)) {
            driver(g,p,call(g,z,q,f,side),f,side,(n-1) as nat)
        } else {z}
    }}
}
pub proof fn complete(g:PublicGame,p:Policy,z:Replay,f:Fresh,side:SidePort,n:nat)
    requires g.mode==Mode::RouteEquivalent,match_state(g,z),
    ensures driver(g,p,z,f,side,n).raw==g.run(p,z.raw,f,side,n),match_state(g,driver(g,p,z,f,side,n)),
    decreases n,
{
    if n>0 {if let Some(q)=p(g.names,z.raw.view) {if g.allowed(z.raw,q) {
        one(g,z,q,f,side);complete(g,p,call(g,z,q,f,side),f,side,(n-1) as nat);
    }}}
}
}
