// The queue surface publishes no separate protocol terminal item. A user's stop rule
// can still end at the empty prefix or any mapped release/delivery.
pub mod queue_stop {
use super::*;
use stopped_public_observer::{Item,Cut,Rule,cut,step};
verus! {
pub open spec fn word<'a,R,E>(surface:Seq<Surface<'a,R>>,show:spec_fn(Surface<'a,R>)->E)->Seq<Item<E>> {
    surface.map(|_:int,e:Surface<'a,R>|Item{token:show(e),terminal:false})
}
pub open spec fn view<'a,R,E,K>(surface:Seq<Surface<'a,R>>,show:spec_fn(Surface<'a,R>)->E,
                                seed:K,rule:Rule<K,E>)->Cut<E>{
    cut(seed,rule,word(surface,show))
}
proof fn appended<'a,R,E,K>(surface:Seq<Surface<'a,R>>,e:Surface<'a,R>,show:spec_fn(Surface<'a,R>)->E,
                             seed:K,rule:Rule<K,E>)
    ensures view(surface.push(e),show,seed,rule)
        ==step(seed,rule,view(surface,show,seed,rule),Item{token:show(e),terminal:false}),
{
    let z=word(surface.push(e),show);
    assert(z.drop_last() =~= word(surface,show));
    assert(z.last()==Item{token:show(e),terminal:false});
}
pub fn release<'a,G:TrafficOracle,P:PublicProjection,H:Digest,T:Selector,E,K>(
    target:&mut Causal<'a,G,P,H,T>,op:Scheduled<'a>,Ghost(show):Ghost<spec_fn(Surface<'a,G::Reply>)->E>,
    Ghost(seed):Ghost<K>,Ghost(rule):Ghost<Rule<K,E>>)->(handle:Option<usize>) where G::Reply:SecondReply,
    requires old(target).valid(),
    ensures ({let prior=view(old(target).arbiter().board().surface(),show,seed,rule);
        let after=view(final(target).arbiter().board().surface(),show,seed,rule);
        match handle{None=>after==prior,Some(i)=>after==step(seed,rule,prior,
            Item{token:show(Surface::Released(i,owner(op),op)),terminal:false})}}),
{
    let ghost before=target.arbiter().board().surface();
    let id=target.release(op);
    if let Some(i)=id {proof{appended(before,Surface::Released(i,owner(op),op),show,seed,rule);}}
    id
}
pub fn turn<'a,G:TrafficOracle,P:PublicProjection,H:Digest,T:Selector,E,K>(
    target:&mut Causal<'a,G,P,H,T>,Ghost(show):Ghost<spec_fn(Surface<'a,G::Reply>)->E>,
    Ghost(seed):Ghost<K>,Ghost(rule):Ghost<Rule<K,E>>)->(result:Turn<G::Reply>) where G::Reply:SecondReply,
    requires old(target).valid(),
    ensures ({let prior=view(old(target).arbiter().board().surface(),show,seed,rule);
        let after=view(final(target).arbiter().board().surface(),show,seed,rule);
        match result{Turn::Wait|Turn::Served(_,_)|Turn::Delivered(_,None)=>after==prior,
          Turn::Delivered(i,Some(answer))=>after==step(seed,rule,prior,
              Item{token:show(Surface::Replied(i,owner(final(target).arbiter().board().input(i)),answer)),terminal:false})}}),
{
    let ghost before=target.arbiter().board().surface();
    let result=target.turn();
    let ghost returned=result;
    proof{if let Turn::Delivered(i,Some(answer))=returned {
        appended(before,Surface::Replied(i,owner(target.arbiter().board().input(i)),answer),show,seed,rule);
    }}
    result
}
}
}
