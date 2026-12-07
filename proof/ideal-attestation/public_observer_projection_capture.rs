// Source-visible attempts, causal release, and the terminal-only format of the same acquired document.
pub mod public_observer_capture {
use super::*;
use multi_context as mc;
use sequential_driver as seq;
use recorded_setup_export::{Document,LabelCodec};
use packet_environment::PacketPort;
use unconditioned_runtime::Gate;
verus! {
pub open spec fn stream<E,V>(xs:Seq<E>,emit:spec_fn(Seq<E>,E)->Seq<V>)->Seq<V> decreases xs.len() {
    if xs.len()==0 {Seq::empty()} else {stream(xs.drop_last(),emit)+emit(xs.drop_last(),xs.last())}
}
pub proof fn online<E,V>(xs:Seq<E>,k:int,emit:spec_fn(Seq<E>,E)->Seq<V>)
    requires 0<=k<=xs.len(),
    ensures stream(xs.take(k),emit).len()<=stream(xs,emit).len(),
        stream(xs,emit).take(stream(xs.take(k),emit).len() as int)==stream(xs.take(k),emit),
    decreases xs.len(),
{
    if k==xs.len(){assert(xs.take(k) =~= xs);let a=stream(xs,emit);assert(a.take(a.len() as int) =~= a);}
    else{
        let p=xs.drop_last();online(p,k,emit);assert(p.take(k) =~= xs.take(k));
        let short=stream(xs.take(k),emit);let prior=stream(p,emit);
        assert(prior.take(short.len() as int).len()<=prior.len());
        assert((prior+emit(p,xs.last())).take(short.len() as int) =~= prior.take(short.len() as int));
    }
}
pub open spec fn terminal<E,V>(xs:Seq<E>,decode:spec_fn(E)->mc::PublicAttempt,reason:spec_fn(Seq<E>)->mc::End,
    label:spec_fn(seq::PublicHistory)->Seq<V>)->Seq<V> {
    label(seq::PublicHistory{attempts:xs.map(|_:int,x:E|decode(x)),end:reason(xs)})
}
// The summary becomes available at completion. A later decision cannot reveal it on an earlier read.
pub enum Read { Waiting, Complete }
pub open spec fn released<E,V>(status:Read,xs:Seq<E>,decode:spec_fn(E)->mc::PublicAttempt,
    reason:spec_fn(Seq<E>)->mc::End,label:spec_fn(seq::PublicHistory)->Seq<V>)->Seq<V> {
    match status {Read::Waiting=>Seq::empty(),Read::Complete=>terminal(xs,decode,reason,label)}
}
// Use the actual #313 acquisition postcondition and the source Format; the event encoding need
// only reproduce the individually recorded attempts and the actual public stop reason on this run.
pub proof fn recorded<E,V,F,R:Gate<V,F>,P:PacketPort,K:mc::Policy,L:seq::Label<V,F,R>,C:LabelCodec<V>>(
    reached:&seq::Reached<V,P>,d:&Document,policy:&K,limit:usize,epochs:usize,contexts:usize,
    events:Seq<E>,decode:spec_fn(E)->mc::PublicAttempt,reason:spec_fn(Seq<E>)->mc::End)
    requires reached.follows::<F,R,K,L>(policy,limit,epochs,contexts),
        d.encodes::<V,C>(seq::visible(&reached.record()),reached.row().start.0,R::handoff(reached.row().start.0)),
        events.map(|_:int,x:E|decode(x))==d.visible().attempts,reason(events)==d.visible().end,
    ensures ({let q=|h:Seq<E>|terminal(h,decode,reason,|t:seq::PublicHistory|L::label(t));
        &&& q(events)==d.label::<V,C>() && q(events)==reached.row().start.0
        &&& d.handoff==R::handoff(q(events))
        &&& released(Read::Waiting,events,decode,reason,|t:seq::PublicHistory|L::label(t)).len()==0
        &&& released(Read::Complete,events,decode,reason,|t:seq::PublicHistory|L::label(t))==d.label::<V,C>()}),
{}
pub proof fn typed<E,V>(h:seq::PublicHistory,events:Seq<E>,decode:spec_fn(E)->mc::PublicAttempt,
    reason:spec_fn(Seq<E>)->mc::End,label:spec_fn(seq::PublicHistory)->Seq<V>)
    requires events.map(|_:int,x:E|decode(x))==h.attempts,reason(events)==h.end,
    ensures terminal(events,decode,reason,label)==label(h),
{}
// The public document already includes its End. Expose it exactly once, after every attempt.
pub enum Observation { Attempt(mc::PublicAttempt), End(mc::End) }
pub open spec fn observations(h:seq::PublicHistory)->Seq<Observation> {
    h.attempts.map(|_:int,a:mc::PublicAttempt|Observation::Attempt(a)).push(Observation::End(h.end))
}
pub open spec fn summary<V>(xs:Seq<Observation>,label:spec_fn(seq::PublicHistory)->Seq<V>)->Seq<V> {
    if xs.len()==0 {Seq::empty()} else {match xs.last() {
        Observation::Attempt(_)=>Seq::empty(),
        Observation::End(end)=>label(seq::PublicHistory{end,attempts:xs.drop_last().map(|_:int,a:Observation|a->Attempt_0)}),
    }}
}
pub proof fn completed<V>(h:seq::PublicHistory,k:int,label:spec_fn(seq::PublicHistory)->Seq<V>)
    requires 0<=k<=h.attempts.len(),
    ensures summary(observations(h),label)==label(h),summary(observations(h).take(k),label).len()==0,
{
    let xs=observations(h);let list=h.attempts.map(|_:int,a:mc::PublicAttempt|Observation::Attempt(a));
    assert(xs.drop_last() =~= list);
    assert(xs.drop_last().map(|_:int,a:Observation|a->Attempt_0) =~= h.attempts);
    if k>0{assert(xs.take(k).last()==xs[k-1]);assert(xs[k-1]==list[k-1]);}
}
pub proof fn document<V,F,R:Gate<V,F>,P:PacketPort,K:mc::Policy,L:seq::Label<V,F,R>,C:LabelCodec<V>>(
    reached:&seq::Reached<V,P>,d:&Document,policy:&K,limit:usize,epochs:usize,contexts:usize,k:int)
    requires reached.follows::<F,R,K,L>(policy,limit,epochs,contexts),
        d.encodes::<V,C>(seq::visible(&reached.record()),reached.row().start.0,R::handoff(reached.row().start.0)),
        0<=k<=d.visible().attempts.len(),
    ensures ({let full=observations(d.visible());let label=|t:seq::PublicHistory|L::label(t);
        &&& summary(full,label)==d.label::<V,C>() && summary(full,label)==reached.row().start.0
        &&& R::handoff(summary(full,label))==d.handoff && summary(full.take(k),label).len()==0}),
{completed(d.visible(),k,|t:seq::PublicHistory|L::label(t));}
pub open spec fn denied(h:seq::PublicHistory)->bool {h.attempts.len()>0 && h.attempts.last().result is Denied}
pub proof fn swapped<V,C:LabelCodec<V>>(common:Law<seq::PublicHistory>,d:&Document,s:&Document,
    label:spec_fn(seq::PublicHistory)->Seq<V>,test:spec_fn(Seq<V>)->nat)
    requires !d.handoff && !s.handoff,d.label::<V,C>()==s.label::<V,C>(),
        label(d.visible())==d.label::<V,C>(),label(s.visible())==s.label::<V,C>(),
        d.visible().end is Terminal,s.visible().end is Terminal,denied(d.visible()),
        s.visible().attempts.len()>0,s.visible().attempts.last().result is PrologueSilent,
    ensures ({let a=d.visible();let b=s.visible();let left=common.push((a,2nat)).push((b,1nat));
        let right=common.push((a,1nat)).push((b,2nat));let f=|h:seq::PublicHistory|if denied(h){1nat}else{0nat};
        &&& weight(left)==weight(right) && weight(left)==weight(common)+3
        &&& expectation(left,f)==expectation(right,f)+1
        &&& expectation(left,|x:seq::PublicHistory|test(label(x)))==expectation(right,|x:seq::PublicHistory|test(label(x))) }),
{
    let a=d.visible();let b=s.visible();let x=common.push((a,2nat));let y=common.push((a,1nat));
    assert(x.drop_last() =~= common);assert(y.drop_last() =~= common);
    assert(x.push((b,1nat)).drop_last() =~= x);assert(y.push((b,2nat)).drop_last() =~= y);
    reveal_with_fuel(weight,3);reveal_with_fuel(expectation,3);
}
}
}
