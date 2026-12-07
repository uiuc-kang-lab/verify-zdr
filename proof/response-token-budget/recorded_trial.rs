//! Transfer measured application records to the original sampler's game types.
//! Commands, public observations, state, coins and host actions keep their types.
use crate::{original_game as game, recorded_world as records};
use game::{game_word_trial as words,trial_sampling as sampling};
use joint_environment as app;
use vstd::prelude::*;

verus! {

pub open spec fn delivered(r:app::PrivateReply)->game::PrivateReply {
    game::PrivateReply{address:r.address,reply:match r.reply {
        app::Reply::Connected=>game::Reply::Connected,
        app::Reply::Closed=>game::Reply::Closed,
        app::Reply::Record(bytes)=>game::Reply::Record(bytes),
    }}
}

spec fn restore(r:game::PrivateReply)->app::PrivateReply {
    app::PrivateReply{address:r.address,reply:match r.reply {
        game::Reply::Connected=>app::Reply::Connected,
        game::Reply::Closed=>app::Reply::Closed,
        game::Reply::Record(bytes)=>app::Reply::Record(bytes),
    }}
}

proof fn round_trip(r:app::PrivateReply)
    ensures restore(delivered(r))==r,
{
    match r.reply {
        app::Reply::Connected=>{},app::Reply::Closed=>{},app::Reply::Record(_)=>{},
    }
}

pub open spec fn replies(rs:Seq<app::PrivateReply>)->Seq<game::PrivateReply> {
    rs.map(|_:int,r:app::PrivateReply|delivered(r))
}

pub open spec fn row<P>(r:app::Round<P>)->game::Round<P> {
    game::Round{signal:r.signal,public:r.public,private:replies(r.private)}
}

pub open spec fn history<P>(h:app::History<P>)->game::History<P> {
    h.map(|_:int,r:app::Round<P>|row(r))
}

/// An environment can distinguish reply kind, address, bytes, count and order.
pub proof fn faithful(a:Seq<app::PrivateReply>,b:Seq<app::PrivateReply>)
    ensures (replies(a)==replies(b))==(a==b),
{
    if replies(a)==replies(b) {
        assert(replies(a).len()==a.len() && replies(b).len()==b.len());
        assert forall|i:int| 0<=i<a.len() implies #[trigger] a[i]==b[i] by {
            assert(delivered(a[i])==replies(a)[i] && delivered(b[i])==replies(b)[i]);
            round_trip(a[i]);round_trip(b[i]);
        }
        assert(a =~= b);
    }
}

pub open spec fn lift<S,C,P,U,A>(w:app::World<S,C,P,U,A>)->game::World<S,C,P,U,A> {
    |s:S,u:U,a:A,c:C| {
        let result=w(s,u,a,c);
        (result.0,result.1,replies(result.2))
    }
}

pub open spec fn environment<P,U>(e:game::Env<P,U>)->app::Env<P,U> {
    |h:app::History<P>| e(history(h))
}

pub proof fn same_run<S,C,P,U,A>(w:app::World<S,C,P,U,A>,e:game::Env<P,U>,host:game::Host<P,A>,
    s:S,h:app::History<P>,tape:Seq<C>)
    ensures game::run(lift(w),e,host,s,history(h),tape)==
        history(app::run(w,environment(e),host,s,h,tape)),
    decreases tape.len(),
{
    if tape.len()>0 {
        if let Some(cmd)=e(history(h)) {
            assert(game::host_history(history(h)) =~= app::host_history(h));
            let (next,r)=app::advance(w,host,s,h,cmd,tape[0]);
            assert(game::advance(lift(w),host,s,history(h),cmd,tape[0])==(next,row(r)));
            assert(history(h.push(r)) =~= history(h).push(row(r)));
            same_run(w,e,host,next,h.push(r),tape.skip(1));
        }
    }
}

/// Interpret one sampler index in the application's coin type. A comparison
/// with the entire bounded cursor in its state uses a unit coin here.
pub open spec fn draw_world<S,C,P,U,A>(w:game::World<S,C,P,U,A>,read:spec_fn(nat)->C)
    ->game::World<S,nat,P,U,A> {
    |s:S,u:U,a:A,i:nat| w(s,u,a,read(i))
}

pub open spec fn tape<C>(indices:Seq<nat>,read:spec_fn(nat)->C)->Seq<C> {
    indices.map(|_:int,i:nat|read(i))
}

proof fn draw_run<S,C,P,U,A>(w:game::World<S,C,P,U,A>,read:spec_fn(nat)->C,e:game::Env<P,U>,
    host:game::Host<P,A>,s:S,h:game::History<P>,coins:Seq<nat>)
    ensures game::run(draw_world(w,read),e,host,s,h,coins)==game::run(w,e,host,s,h,tape(coins,read)),
    decreases coins.len(),
{
    if coins.len()>0 {
        if let Some(cmd)=e(h) {
            let (n,r)=game::advance(w,host,s,h,cmd,read(coins[0]));
            assert(tape(coins,read)[0]==read(coins[0]));
            assert(tape(coins,read).skip(1) =~= tape(coins.skip(1),read));
            draw_run(w,read,e,host,n,h.push(r),coins.skip(1));
        }
    }
}

/// The original observer and actual sampled tape evaluate the recorded run.
/// Coverage can end with an environment stop before the last tape block.
pub proof fn sampled_vote<Z,S,C,P,U,A>(initial:spec_fn(Z)->S,obs:sampling::Observer<Z,P,U,A>,
    z:Z,raw:Seq<bool>,d:nat,read:spec_fn(nat)->C,table:records::Table<S,C,P,U,A>,off:app::World<S,C,P,U,A>,
    xs:Seq<records::Step<S,C,P,U,A>>)
    requires raw.len()==16*d,
        records::aligned(table,environment(obs(z).env),obs(z).host,initial(z),Seq::empty(),
            tape(crate::fair_word::fair_horizon::words(raw,d),read),xs),
        xs.len()==d || (obs(z).env)(history(records::trail(xs))).is_none(),
    ensures ({
        let v=sampling::sample(words::sampler(initial),obs,words::horizon(d),z,raw);
        let w=draw_world(lift(records::world(table,off)),read);
        &&& game::run(w,v.env,v.host,v.state,Seq::empty(),v.tape)==history(records::trail(xs))
        &&& game::bit(w,v)==(if (obs(z).test)(history(records::trail(xs))){1nat}else{0nat})
    }),
{
    words::sampled(initial,obs,z,raw,d);
    let v=sampling::sample(words::sampler(initial),obs,words::horizon(d),z,raw);
    let w=records::world(table,off);
    let empty=Seq::<app::Round<P>>::empty();
    let past=records::trail(xs);
    assert(history(empty) =~= Seq::<game::Round<P>>::empty());
    assert(empty+past =~= past);
    records::suffix(table,off,environment(v.env),v.host,v.state,empty,tape(v.tape,read),xs);
    same_run(w,v.env,v.host,v.state,empty,tape(v.tape,read));
    draw_run(lift(w),read,v.env,v.host,v.state,history(empty),v.tape);
}


pub type Evidence<S,C,P,U,A> = spec_fn(game::Trial<S,nat,P,U,A>)
    ->Option<Seq<records::Step<S,C,P,U,A>>>;

/// A partial or malformed record earns no certified vote. A zero-length
/// record can certify a genuine immediate stop or empty tape.
pub open spec fn vote<S,C,P,U,A>(t:records::Table<S,C,P,U,A>,v:game::Trial<S,nat,P,U,A>,
    read:spec_fn(nat)->C,evidence:Evidence<S,C,P,U,A>)->Option<nat> {
    match evidence(v) {
        Some(xs) if records::aligned(t,environment(v.env),v.host,v.state,Seq::empty(),tape(v.tape,read),xs)
            && (xs.len()==v.tape.len() || (v.env)(history(records::trail(xs))).is_none()) =>
                Some(if (v.test)(history(records::trail(xs))){1nat}else{0nat}),
        _=>None,
    }
}

pub open spec fn extends<S,C,P,U,A>(w:app::World<S,C,P,U,A>,t:records::Table<S,C,P,U,A>)->bool {
    forall|k:records::Key<S,C,U,A>|t.dom().contains(k) ==> w(k.0,k.1,k.2,k.3)==#[trigger] t[k]
}

proof fn certified<S,C,P,U,A>(w:app::World<S,C,P,U,A>,t:records::Table<S,C,P,U,A>,
    v:game::Trial<S,nat,P,U,A>,read:spec_fn(nat)->C,e:Evidence<S,C,P,U,A>)
    requires extends(w,t),
    ensures vote(t,v,read,e) matches Some(n) ==> game::bit(draw_world(lift(w),read),v)==n,
{
    if vote(t,v,read,e).is_some() {
        let xs=e(v).unwrap();
        assert(records::world(t,w) =~= w);
        let empty=Seq::<app::Round<P>>::empty();
        let past=records::trail(xs);
        records::suffix(t,w,environment(v.env),v.host,v.state,empty,tape(v.tape,read),xs);
        assert(empty+past =~= past);
        assert(history(empty) =~= Seq::<game::Round<P>>::empty());
        same_run(w,v.env,v.host,v.state,empty,tape(v.tape,read));
        draw_run(lift(w),read,v.env,v.host,v.state,history(empty),v.tape);
    }
}

/// Every unresolved trial remains in its original law, at its full multiplicity.
/// Applies directly to sampling::trials as well as to individual game-arm laws.
pub proof fn acceptance<S,C,P,U,A>(w:app::World<S,C,P,U,A>,t:records::Table<S,C,P,U,A>,
    rows:game::finite_oracle::Law<game::Trial<S,nat,P,U,A>>,read:spec_fn(nat)->C,e:Evidence<S,C,P,U,A>)
    requires extends(w,t),
    ensures ({
        let known=game::finite_oracle::expectation(rows,|v:game::Trial<S,nat,P,U,A>|vote(t,v,read,e).unwrap_or(0));
        let unknown=game::finite_oracle::expectation(rows,|v:game::Trial<S,nat,P,U,A>|if vote(t,v,read,e).is_none(){1nat}else{0nat});
        known<=game::shared_bit::accepts(draw_world(lift(w),read),rows)<=known+unknown
    }),
    decreases rows.len(),
{
    if rows.len()>0 {
        let (v,m)=rows.last();
        acceptance(w,t,rows.drop_last(),read,e);
        certified(w,t,v,read,e);
        let b=game::bit(draw_world(lift(w),read),v);
        if vote(t,v,read,e).is_none() {
            assert(b==0 || b==1);
            assert(m*b<=m) by(nonlinear_arith) requires b<=1;
        }
    }
}

}
