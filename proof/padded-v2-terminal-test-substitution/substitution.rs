//! The selected timed terminal driver's motion is independent of its final test.
use crate::{auxiliary as aux, direct_receive as direct, envelope as host, hybrid,
    machine as m, native_scored as native, packet_chunks as chunks, prepending_terminal as terminal,
    serial_timing as serial, timing_session as timed};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

pub type Setup<P,B,C,G,K,Q,V,Z> = timed::Setup<P,B,C,G,K,Q,V,Z>;
pub type Session<B,C,G,K,Q,V> = serial::Session<B,C,G,K,Q,V>;
pub type Test<Z,Q,V> = host::Test<Z,timed::Action<Q>,timed::Public<V>,aux::Private>;

pub open spec fn retest<P: Primitives,B,C,G,K,Q,V,Z>(
    p: Setup<P,B,C,G,K,Q,V,Z>, test: Test<Z,Q,V>,
) -> Setup<P,B,C,G,K,Q,V,Z> {
    timed::Setup { test, ..p }
}

pub open spec fn motion<S>(x: m::Driver<S>, y: m::Driver<S>) -> bool {
    x.choose == y.choose && x.receive == y.receive
}

proof fn timed_motion<D: Hash,P: Primitives,B,C,G,K,Q,V,Z>(
    p: Setup<P,B,C,G,K,Q,V,Z>, test: Test<Z,Q,V>,
)
    ensures motion(timed::driver::<D,_,_,_,_,_,_,_,_>(p),
        timed::driver::<D,_,_,_,_,_,_,_,_>(retest(p,test))),
{
    let q = retest(p,test);
    let old = timed::driver::<D,_,_,_,_,_,_,_,_>(p);
    let new = timed::driver::<D,_,_,_,_,_,_,_,_>(q);
    assert(old.choose =~= new.choose) by {
        assert forall|s: timed::Session<B,C,G,K,Q,V>| #[trigger] (old.choose)(s) == (new.choose)(s) by {
            assert(timed::underlying::<D,_,_,_,_,_,_,_,_>(p,s) == timed::underlying::<D,_,_,_,_,_,_,_,_>(q,s));
        }
    }
    assert(old.receive =~= new.receive) by {
        assert forall|s: timed::Session<B,C,G,K,Q,V>, e: m::Event|
                #[trigger] (old.receive)(s,e) == (new.receive)(s,e) by {
            assert(timed::underlying::<D,_,_,_,_,_,_,_,_>(p,s) == timed::underlying::<D,_,_,_,_,_,_,_,_>(q,s));
            assert(timed::selected(p,s) == timed::selected(q,s));
            assert(timed::timing_at::<D,_,_,_,_,_,_,_,_>(p,s,e) == timed::timing_at::<D,_,_,_,_,_,_,_,_>(q,s,e));
        }
    }
}

proof fn serial_motion<D: Hash,P: Primitives,B,C,G,K,Q,V,Z>(
    p: Setup<P,B,C,G,K,Q,V,Z>, test: Test<Z,Q,V>, boundary: serial::Source<Q,V>,
)
    ensures motion(serial::driver::<D,_,_,_,_,_,_,_,_>(p,boundary),
        serial::driver::<D,_,_,_,_,_,_,_,_>(retest(p,test),boundary)),
{
    timed_motion::<D,_,_,_,_,_,_,_,_>(p,test);
    let q = retest(p,test);
    let old = serial::driver::<D,_,_,_,_,_,_,_,_>(p,boundary);
    let new = serial::driver::<D,_,_,_,_,_,_,_,_>(q,boundary);
    assert(old.choose =~= new.choose) by {
        assert forall|s: Session<B,C,G,K,Q,V>| #[trigger] (old.choose)(s) == (new.choose)(s) by {
            assert(serial::plan::<D,_,_,_,_,_,_,_,_>(p,boundary,s) == serial::plan::<D,_,_,_,_,_,_,_,_>(q,boundary,s));
        }
    }
    assert(old.receive =~= new.receive) by {
        assert forall|s: Session<B,C,G,K,Q,V>, e: m::Event|
                #[trigger] (old.receive)(s,e) == (new.receive)(s,e) by {
            assert(serial::plan::<D,_,_,_,_,_,_,_,_>(p,boundary,s) == serial::plan::<D,_,_,_,_,_,_,_,_>(q,boundary,s));
        }
    }
}

proof fn direct_motion<D: Hash,P: Primitives,B,C,G,K,Q,V,Z>(
    p: Setup<P,B,C,G,K,Q,V,Z>, test: Test<Z,Q,V>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
)
    ensures motion(direct::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns),
        direct::driver::<D,_,_,_,_,_,_,_,_>(retest(p,test),boundary,returns)),
{
    serial_motion::<D,_,_,_,_,_,_,_,_>(p,test,boundary);
    let q = retest(p,test);
    let old = direct::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns);
    let new = direct::driver::<D,_,_,_,_,_,_,_,_>(q,boundary,returns);
    assert(old.choose =~= new.choose) by {
        assert forall|s: Session<B,C,G,K,Q,V>| #[trigger] (old.choose)(s) == (new.choose)(s) by {
            assert(direct::selected::<D,_,_,_,_,_,_,_,_>(p,returns,s) == direct::selected::<D,_,_,_,_,_,_,_,_>(q,returns,s));
            assert(timed::underlying::<D,_,_,_,_,_,_,_,_>(p,s.timed) == timed::underlying::<D,_,_,_,_,_,_,_,_>(q,s.timed));
        }
    }
    assert(old.receive =~= new.receive) by {
        assert forall|s: Session<B,C,G,K,Q,V>, e: m::Event|
                #[trigger] (old.receive)(s,e) == (new.receive)(s,e) by {
            let selected = direct::selected::<D,_,_,_,_,_,_,_,_>(p,returns,s);
            assert(selected == direct::selected::<D,_,_,_,_,_,_,_,_>(q,returns,s));
            if let Some(r) = selected {
                assert(timed::underlying::<D,_,_,_,_,_,_,_,_>(p,s.timed) == timed::underlying::<D,_,_,_,_,_,_,_,_>(q,s.timed));
                assert(timed::selected(p,s.timed) == timed::selected(q,s.timed));
                assert(direct::disclosed(p,s.timed,r) == direct::disclosed(q,s.timed,r));
            }
        }
    }
}

pub proof fn terminal_motion<D: Hash,P: Primitives,B,C,G,K,Q,V,Z>(
    p: Setup<P,B,C,G,K,Q,V,Z>, test: Test<Z,Q,V>, boundary: serial::Source<Q,V>,
    returns: direct::Source<Q,V>, stops: terminal::Source<Q,V>,
)
    ensures motion(terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops),
        terminal::driver::<D,_,_,_,_,_,_,_,_>(retest(p,test),boundary,returns,stops)),
{
    direct_motion::<D,_,_,_,_,_,_,_,_>(p,test,boundary,returns);
    let q = retest(p,test);
    let old = terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops);
    let new = terminal::driver::<D,_,_,_,_,_,_,_,_>(q,boundary,returns,stops);
    assert(old.choose =~= new.choose) by {
        assert forall|s: Session<B,C,G,K,Q,V>| #[trigger] (old.choose)(s) == (new.choose)(s) by {
            assert(terminal::plan::<D,_,_,_,_,_,_,_,_>(p,stops,s) == terminal::plan::<D,_,_,_,_,_,_,_,_>(q,stops,s));
        }
    }
    assert(old.receive =~= new.receive) by {
        assert forall|s: Session<B,C,G,K,Q,V>, e: m::Event|
                #[trigger] (old.receive)(s,e) == (new.receive)(s,e) by {
            assert(terminal::plan::<D,_,_,_,_,_,_,_,_>(p,stops,s) == terminal::plan::<D,_,_,_,_,_,_,_,_>(q,stops,s));
        }
    }
}

pub proof fn terminal_score<D: Hash,P: Primitives,B,C,G,K,Q,V,Z>(
    p: Setup<P,B,C,G,K,Q,V,Z>, boundary: serial::Source<Q,V>, returns: direct::Source<Q,V>,
    stops: terminal::Source<Q,V>, s: Session<B,C,G,K,Q,V>,
)
    ensures (terminal::driver::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops).vote)(s)
        == (p.test)(p.native.tape,s.timed.journal),
{}

proof fn same_step<S>(channels: Seq<m::Channel>, x: m::Driver<S>, y: m::Driver<S>, s: m::State<S>, c: m::Command)
    requires motion(x,y),
    ensures m::step(channels,x,s,c) == m::step(channels,y,s,c),
{
    match c {
        m::Command::Launch(_) => {},
        m::Command::Submit(_,_,_) => {},
        m::Command::Local => {},
    }
}

pub proof fn same_run<S>(channels: Seq<m::Channel>, x: m::Driver<S>, y: m::Driver<S>, s: m::State<S>, fuel: nat)
    requires motion(x,y),
    ensures m::run(channels,x,s,fuel) == m::run(channels,y,s,fuel),
    decreases fuel,
{
    if fuel > 0 {
        if let Some(cmd) = (x.choose)(s.local) {
            same_step(channels,x,y,s,cmd);
            same_run(channels,x,y,m::step(channels,x,s,cmd),(fuel-1) as nat);
        }
    }
}

pub proof fn same_advance<S>(channels: Seq<m::Channel>, x: m::Driver<S>, y: m::Driver<S>, at: chunks::Cursor<S>, steps: nat)
    requires motion(x,y),
    ensures chunks::advance(channels,x,at,steps) == chunks::advance(channels,y,at,steps),
    decreases steps,
{
    if steps > 0 && at.remaining > 0 {
        if let Some(cmd) = (x.choose)(at.state.local) {
            same_step(channels,x,y,at.state,cmd);
            let next = chunks::Cursor {
                state: m::step(channels,x,at.state,cmd), remaining: (at.remaining-1) as nat,
            };
            same_advance(channels,x,y,next,(steps-1) as nat);
        }
    }
}

pub proof fn original_experiment<D: Hash,P: Primitives,B,C,G,K,Q,V,Z>(
    p: Setup<P,B,C,G,K,Q,V,Z>, test: Test<Z,Q,V>, boundary: serial::Source<Q,V>,
    returns: direct::Source<Q,V>, stops: terminal::Source<Q,V>, roster: hybrid::Roster,
    body: native::Body<B,C,G,K,Q,V>, epoch: nat, address: nat, fuel: nat,
    channels: Seq<m::Channel>, prefix: nat,
)
    ensures ({
        let old = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,roster,body,epoch,address,fuel);
        let new = terminal::experiment::<D,_,_,_,_,_,_,_,_>(retest(p,test),boundary,returns,stops,roster,body,epoch,address,fuel);
        let state = m::initial(old.initial,channels.len());
        let start = chunks::Cursor { state, remaining: fuel };
        let end = m::run(channels,old.driver,state,fuel);
        let retested = m::run(channels,new.driver,m::initial(new.initial,channels.len()),new.fuel);
        &&& old.roster == new.roster && old.fuel == new.fuel && old.initial == new.initial
        &&& old.policy == new.policy && old.journal == new.journal
        &&& motion(old.driver,new.driver)
        &&& chunks::advance(channels,old.driver,start,prefix) == chunks::advance(channels,new.driver,start,prefix)
        &&& end == retested
        &&& (old.journal)(end) == (new.journal)(retested)
        &&& new.test == test
        &&& (new.driver.vote)(retested) == test(p.native.tape,(old.journal)(end))
    }),
{
    let old = terminal::experiment::<D,_,_,_,_,_,_,_,_>(p,boundary,returns,stops,roster,body,epoch,address,fuel);
    let q = retest(p,test);
    let new = terminal::experiment::<D,_,_,_,_,_,_,_,_>(q,boundary,returns,stops,roster,body,epoch,address,fuel);
    terminal_motion::<D,_,_,_,_,_,_,_,_>(p,test,boundary,returns,stops);
    let state = m::initial(old.initial,channels.len());
    let start = chunks::Cursor { state, remaining: fuel };
    same_run(channels,old.driver,new.driver,state,fuel);
    same_advance(channels,old.driver,new.driver,start,prefix);
    terminal_score::<D,_,_,_,_,_,_,_,_>(q,boundary,returns,stops,m::run(channels,old.driver,state,fuel));
}

} // verus!
