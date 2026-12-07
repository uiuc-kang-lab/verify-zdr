//! Read-set return of a single valid, enrolled process pidfd.
//! Verify with "verus --crate-type=lib sender_exit_readset.rs".
#[path = "joint_environment.rs"]
mod joint;
#[path = "sender_reap_order.rs"]
mod reap;
use joint as j;
use vstd::prelude::*;

verus! {

// Linux v6.18.62 fs/select.c:do_select puts a requested fd into res_in if
// its driver mask intersects POLLIN_SET (IN, RDNORM, RDBAND, HUP, ERR, NVAL).
// The enrolled read set contains only fd; write and exception sets are empty.
// At a successful ordinary return exactly one ready bit increments retval.
pub struct Returned { pub count: nat, pub read_fds: Seq<nat> }

pub open spec fn output(mask: u16, fd: nat) -> Returned {
    if mask & 249u16 != 0u16 { Returned { count: 1, read_fds: seq![fd] } }
    else { Returned { count: 0, read_fds: Seq::empty() } }
}

pub proof fn pidfs_readset(fd: nat, task: bool, exited: bool, delayed: bool)
    ensures ({
        let result = output(reap::raw_pidfs(task,exited,delayed),fd);
        let ready = !task || (exited && !delayed);
        &&& result.count == (if ready {1nat} else {0nat})
        &&& result.read_fds == (if ready {seq![fd]} else {Seq::empty()})
    }),
{
    assert(81u16 & 249u16 != 0u16) by(bit_vector);
    assert(65u16 & 249u16 != 0u16) by(bit_vector);
    assert((0u16 & 249u16) == 0u16) by(bit_vector);
}

// One application round can contain a host or recipient event between any two
// syscall events. Give each retry its actual fd, attempted timeout, and entry
// and return clocks. The generic O carries every remaining observable, e.g.
// actual syscall arguments, timeout copyback, scheduling, individual kernel
// events if observable, and any library rejection before a syscall. All
// equations keep O verbatim. A stopped pending wait has no invented return.
pub enum Event<T> {
    Other,
    Enter { ns: nat, fd: nat, timeout_ns: nat },
    Timeout { ns: nat, fd: nat },
    Error { ns: nat, fd: nat, errno: int },
    Ready { ns: nat, fd: nat, value: T },
}
pub type Public<O,T> = (O, Event<T>);

// Only a completed, ordinary readable result is tagged Ready. bool in the
// raw machine records whether the deciding lookup still found the exited
// task. It is an internal proof witness, never a release or a simulator coin.
pub open spec fn on_ready<T,V>(event: Event<T>, f: spec_fn(nat,T)->V) -> Event<V> {
    match event {
        Event::Other => Event::Other,
        Event::Enter { ns, fd, timeout_ns } => Event::Enter { ns, fd, timeout_ns },
        Event::Timeout { ns, fd } => Event::Timeout { ns, fd },
        Event::Error { ns, fd, errno } => Event::Error { ns, fd, errno },
        Event::Ready { ns, fd, value } => Event::Ready { ns, fd, value:f(fd,value) },
    }
}

pub open spec fn raw_output() -> spec_fn(nat,bool)->Returned {
    |fd:nat,task:bool| output(reap::raw_pidfs(task,true,false),fd)
}
pub open spec fn singleton() -> spec_fn(nat,())->Returned {
    |fd:nat,_:()| Returned { count:1, read_fds:seq![fd] }
}

pub open spec fn map_world<S,C,O,T,V,U,A>(world: j::World<S,C,Public<O,T>,U,A>,
    f: spec_fn(nat,T)->V) -> j::World<S,C,Public<O,V>,U,A> {
    |s:S,u:U,a:A,c:C| {
        let (next,(other,event),delivery) = world(s,u,a,c);
        (next,(other,on_ready(event,f)),delivery)
    }
}

// Applying the real kernel export to every reachable positive return is
// equivalent to forgetting the zombie/reaped witness and filling the known
// slot. Neither operation adds rows, merges failures, changes private replies
// or alters how the underlying state evolves.
pub proof fn kernel_factor<S,C,O,U,A>(w: j::World<S,C,Public<O,bool>,U,A>)
    ensures map_world(w,raw_output()) ==
        map_world(map_world(w,|_:nat,_:bool|()),singleton()),
{
    assert forall|s:S,u:U,a:A,c:C|
        #[trigger] map_world(w,raw_output())(s,u,a,c) ==
        map_world(map_world(w,|_:nat,_:bool|()),singleton())(s,u,a,c) by {
        match w(s,u,a,c).1.1 {
            Event::Ready { fd, value, .. } => { pidfs_readset(fd,value,true,false); }
            _ => {},
        }
    }
    assert(map_world(w,raw_output()) =~= map_world(map_world(w,|_:nat,_:bool|()),singleton()));
}

pub open spec fn history<O>(h:j::History<Public<O,()>>) -> j::History<Public<O,Returned>> {
    h.map(|_:int,r:j::Round<Public<O,()>>| j::Round {
        signal:r.signal, public:(r.public.0,on_ready(r.public.1,singleton())), private:r.private,
    })
}
pub open spec fn public_history<O>(h:j::HostHistory<Public<O,()>>) -> j::HostHistory<Public<O,Returned>> {
    h.map(|_:int,r:(j::Bytes,Public<O,()>)| (r.0,(r.1.0,on_ready(r.1.1,singleton()))))
}

pub proof fn stopped_history<S,C,O,U,A>(w:j::World<S,C,Public<O,()>,U,A>, s:S,
    env:j::Env<Public<O,Returned>,U>,host:j::Host<Public<O,Returned>,A>,
    h:j::History<Public<O,()>>, tape:Seq<C>)
    ensures j::run(map_world(w,singleton()),env,host,s,history(h),tape) ==
        history(j::run(w,|k:j::History<Public<O,()>>|env(history(k)),
            |k:j::HostHistory<Public<O,()>>,b:j::Bytes|host(public_history(k),b),s,h,tape)),
    decreases tape.len(),
{
    let eh=history(h);
    assert(j::host_history(eh) =~= public_history(j::host_history(h)));
    if tape.len()>0 && env(eh).is_some() {
        let cmd=env(eh).unwrap();
        let (next,row)=j::advance(w,|k:j::HostHistory<Public<O,()>>,b:j::Bytes|host(public_history(k),b),
            s,h,cmd,tape[0]);
        let full=j::advance(map_world(w,singleton()),host,s,eh,cmd,tape[0]).1;
        assert(history(h.push(row)) =~= eh.push(full));
        stopped_history(w,next,env,host,h.push(row),tape.skip(1));
    }
}

// The same full strategy and test are translated the same way in both arms.
// Equality for each tape transfers the full gap bound with zero additive fee
// under every original law, including correlated adaptive stopping policies.
pub open spec fn translated<S,C,O,U,A>(t:j::Trial<S,C,Public<O,Returned>,U,A>)
    -> j::Trial<S,C,Public<O,()>,U,A> {
    j::Trial {
        env:|h:j::History<Public<O,()>>|(t.env)(history(h)),
        host:|h:j::HostHistory<Public<O,()>>,b:j::Bytes|(t.host)(public_history(h),b),
        test:|h:j::History<Public<O,()>>|(t.test)(history(h)), state:t.state, tape:t.tape,
    }
}
pub proof fn same_test_bit<S,C,O,U,A>(w:j::World<S,C,Public<O,()>,U,A>,
    t:j::Trial<S,C,Public<O,Returned>,U,A>)
    ensures j::bit(map_world(w,singleton()),t) == j::bit(w,translated(t)),
{
    assert(history::<O>(Seq::empty()) =~= Seq::empty());
    stopped_history(w,t.state,t.env,t.host,Seq::empty(),t.tape);
}

// An ideal publisher reconstructs membership from its ordinary ready marker
// and the already-visible descriptor at the return. The functionality and its
// input, private deliveries, and permitted releases are literally preserved.
pub proof fn online_publisher<F,M,K,T,O,U,A,D,L>(propose:j::Propose<M,A,T,D>,
    functionality:j::Functionality<F,U,A,D,K,L>, publish:j::Publish<M,A,D,L,T,Public<O,()>>)
    ensures map_world(j::ideal(propose,functionality,publish),singleton()) ==
        j::ideal(propose,functionality,|m:M,a:A,d:D,l:L,t:T| {
            let (n,(other,event))=publish(m,a,d,l,t);
            (n,(other,on_ready(event,singleton())))
        })
{
    assert(map_world(j::ideal(propose,functionality,publish),singleton()) =~=
        j::ideal(propose,functionality,|m:M,a:A,d:D,l:L,t:T| {
            let (n,(other,event))=publish(m,a,d,l,t);
            (n,(other,on_ready(event,singleton())))
        }));
}

// Compare the concrete exported real trial directly to the expanded ideal
// trial. The signed difference is identical, pointwise, to the residual game
// with the ready marker alone. Trial marginals keep their own states/tapes.
// The same translated host/environment/test is used whenever the original
// trials share a strategy. Taking expectations preserves this equality.
pub proof fn zero_extra_gap<S,R,C,T,O,U,A>(
    native:j::World<S,C,Public<O,bool>,U,A>, ideal:j::World<R,T,Public<O,()>,U,A>,
    lt:j::Trial<S,C,Public<O,Returned>,U,A>, rt:j::Trial<R,T,Public<O,Returned>,U,A>)
    ensures (j::bit(map_world(native,raw_output()),lt) as int) -
              (j::bit(map_world(ideal,singleton()),rt) as int)
        == (j::bit(map_world(native,|_:nat,_:bool|()),translated(lt)) as int) -
              (j::bit(ideal,translated(rt)) as int),
{
    kernel_factor(native);
    same_test_bit(map_world(native,|_:nat,_:bool|()),lt);
    same_test_bit(ideal,rt);
}

}
