//! Logical ordering of attempted Noise seed fills across externally started workers.
use vstd::prelude::*;
verus! {
pub type Key=[u8;32];
pub enum Event { Static(Option<Key>), Ephemeral(Option<Seq<u8>>) }
pub tracked struct Log {pub ghost events:Seq<Event>}
pub enum Start { Before, Static(Option<Key>), Both(Key,Option<Seq<u8>>) }
pub open spec fn calls(s:Start)->Seq<Event> {
    match s {Start::Before=>seq![],Start::Static(k)=>seq![Event::Static(k)],
        Start::Both(k,e)=>seq![Event::Static(Some(k)),Event::Ephemeral(e)]}
}
pub open spec fn history(starts:Seq<Start>)->Seq<Event> decreases starts.len(){
    if starts.len()==0 {seq![]}else{history(starts.drop_last())+calls(starts.last())}
}
pub proof fn next(prefix:Seq<Start>,s:Start)
    ensures history(prefix.push(s))==history(prefix)+calls(s),
        match s {
            Start::Before=>history(prefix.push(s)).len()==history(prefix).len(),
            Start::Static(k)=>history(prefix.push(s))[history(prefix).len() as int]==Event::Static(k)
                && history(prefix.push(s)).len()==history(prefix).len()+1,
            Start::Both(k,e)=>history(prefix.push(s))[history(prefix).len() as int]==Event::Static(Some(k))
                && history(prefix.push(s))[history(prefix).len() as int+1]==Event::Ephemeral(e)
                && history(prefix.push(s)).len()==history(prefix).len()+2
        },
{
    assert(prefix.push(s).drop_last() =~= prefix);
    match s {Start::Before=>{},Start::Static(_)=>{},Start::Both(_,_)=>{}}
}
/// Join the observations at the two original call sites. A worker that never
/// reaches a site contributes precisely its earlier prefix.
pub proof fn record(prior:Seq<Start>,after_static:Seq<Event>,after_finish:Seq<Event>,ready:Option<Key>)
    requires
        after_static==history(prior) || (exists|k:Option<Key>|after_static==#[trigger] history(prior).push(Event::Static(k))),
        ready matches Some(k) ==> after_static==history(prior).push(Event::Static(Some(k))),
        after_finish==after_static || (ready.is_some() && exists|e:Option<Seq<u8>>|
            after_finish==#[trigger] after_static.push(Event::Ephemeral(e))),
    ensures exists|s:Start| #[trigger] history(prior.push(s))==after_finish,
{
    if after_finish!=after_static {
        let seed=choose|e:Option<Seq<u8>>|after_finish==#[trigger] after_static.push(Event::Ephemeral(e));
        let k=ready.unwrap();let s=Start::Both(k,seed);next(prior,s);
        assert(history(prior)+calls(s) =~= after_finish);
        assert(history(prior.push(s))==after_finish);
    }else if after_static!=history(prior){
        let k=choose|k:Option<Key>|after_static==#[trigger] history(prior).push(Event::Static(k));
        let s=Start::Static(k);next(prior,s);assert(history(prior)+calls(s) =~= after_finish);
        assert(history(prior.push(s))==after_finish);
    }else{next(prior,Start::Before);assert(history(prior.push(Start::Before))==after_finish);}
}
pub proof fn position(starts:Seq<Start>,i:int)
    requires 0<=i<starts.len(),
    ensures ({
        let base=history(starts.take(i)).len() as int;
        history(starts).subrange(base,base+calls(starts[i]).len())==calls(starts[i])
    }),
    decreases starts.len(),
{
    let p=starts.drop_last();
    if i<p.len() {
        position(p,i);assert(p.take(i) =~= starts.take(i));
        let a=history(p.take(i)).len() as int;let b=a+calls(p[i]).len();
        prefix(p,i+1);
        assert(p.take(i+1) =~= p.take(i).push(p[i]));
        next(p.take(i),p[i]);
        assert(b==history(p.take(i+1)).len());
        assert(b<=history(p).len());
        assert(history(starts).subrange(a,b) =~= history(p).subrange(a,b));
    } else {
        assert(starts.take(i) =~= p);
        assert(history(starts).subrange(history(p).len() as int,history(starts).len() as int) =~= calls(starts[i]));
    }
}
pub proof fn prefix(starts:Seq<Start>,cut:int)
    requires 0<=cut<=starts.len(),
    ensures history(starts.take(cut)).is_prefix_of(history(starts)),
    decreases starts.len(),
{
    if cut<starts.len() {
        let p=starts.drop_last();prefix(p,cut);assert(p.take(cut) =~= starts.take(cut));
    } else {assert(starts.take(cut) =~= starts);}
}
}
