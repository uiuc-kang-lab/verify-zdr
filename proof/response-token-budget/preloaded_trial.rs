//! Initialize the comparison cursor on its own fair setup axis in the original
//! finite trial sampler. The observer receives only the original setup.
use crate::{fair_cursor::Cursor, original_game as game,recorded_world as records};
use game::{causal_coin_tree::{fair,Tape},finite_oracle::{self as measure,Law,expectation,weight},
    recorded_trial as typed,trial_sampling as sampling};
use joint_environment as app;
use vstd::prelude::*;

verus! {

pub type Setup<S,J>=(S,J);
pub type State<S,J>=(S,J,Tape,nat);

pub open spec fn start<S,J>(z:Setup<S,J>,bits:Tape)->State<S,J> {(z.0,z.1,bits,0)}

pub open spec fn state<'t,S,J>(x:(S,J,Cursor<'t>))->State<S,J> {
    (x.0,x.1,x.2.tape(),x.2.position())
}

/// Constructor for the ordinary borrowed cursor on the supplied bits.
pub fn initialize<'t,S,J>(s:&S,j:&J,bits:&'t [bool])->(out:Cursor<'t>)
    ensures state((*s,*j,out))==start((*s,*j),bits@),out.valid(),
{Cursor::new(bits)}

/// The mixed dispatcher's committed_recorded entry already issues the
/// original step. Preserve both complete session and journal values and
/// represent its borrowed tape by its contents and exact offset.
pub open spec fn step<'t,S,J,P,U,A>(e:records::Step<(S,J,Cursor<'t>),(),P,U,A>)
    ->records::Step<State<S,J>,(),P,U,A>
{
    records::Step{key:(state(e.key.0),e.key.1,e.key.2,e.key.3),
        result:(state(e.result.0),e.result.1,e.result.2),signal:e.signal}
}

pub proof fn preserve_step<'t,S,J,P,U,A>(e:records::Step<(S,J,Cursor<'t>),(),P,U,A>)
    ensures step(e).row()==e.row(),step(e).key==(state(e.key.0),e.key.1,e.key.2,()),
        step(e).result.0==state(e.result.0),
{}

pub type Packed<S,J>=(Setup<S,J>,Tape);

pub open spec fn sampler<S,J>()->sampling::Sampling<Packed<S,J>,State<S,J>,nat> {
    sampling::Sampling{initial:|x:Packed<S,J>|start(x.0,x.1), draw:|_,_,_|0nat}
}

pub open spec fn observer<S,J,P,U,A>(obs:sampling::Observer<Setup<S,J>,P,U,A>)
    ->sampling::Observer<Packed<S,J>,P,U,A> {
    |x:Packed<S,J>|obs(x.0)
}

pub open spec fn horizon(d:nat)->sampling::Horizon {sampling::Horizon{rounds:d,bits_per_round:0}}

pub open spec fn trial<S,J,P,U,A>(obs:sampling::Observer<Setup<S,J>,P,U,A>,z:Setup<S,J>,bits:Tape,d:nat)
    ->game::Trial<State<S,J>,nat,P,U,A>
{
    game::Trial{env:obs(z).env,host:obs(z).host,test:obs(z).test,state:start(z,bits),
        tape:Seq::new(d,|_:int|0nat)}
}

pub open spec fn trials<S,J,P,U,A>(z:Law<Setup<S,J>>,obs:sampling::Observer<Setup<S,J>,P,U,A>,n:nat,d:nat)
    ->Law<game::Trial<State<S,J>,nat,P,U,A>>
{
    sampling::trials(sampler(),observer(obs),horizon(d),sampling::tickets(z,n))
}

pub proof fn same_observer<S,J,P,U,A>(obs:sampling::Observer<Setup<S,J>,P,U,A>,
    z:Setup<S,J>,x:Tape,y:Tape,d:nat)
    ensures ({
        let l=sampling::sample(sampler(),observer(obs),horizon(d),(z,x),Seq::empty());
        let r=sampling::sample(sampler(),observer(obs),horizon(d),(z,y),Seq::empty());
        &&& l==trial(obs,z,x,d) && r==trial(obs,z,y,d)
        &&& l.env==r.env && l.host==r.host && l.test==r.test && l.tape==r.tape
        &&& l.state==(z.0,z.1,x,0nat) && r.state==(z.0,z.1,y,0nat)
    }),
{
    let l=sampling::sample(sampler(),observer(obs),horizon(d),(z,x),Seq::empty());
    let r=sampling::sample(sampler(),observer(obs),horizon(d),(z,y),Seq::empty());
    assert(l.tape =~= trial(obs,z,x,d).tape);
    assert(r.tape =~= trial(obs,z,y,d).tape);
}

proof fn zero_draw(f:spec_fn(Tape)->nat)
    ensures weight(fair(0))==1,expectation(fair(0),f)==f(Seq::empty()),
{
    let q=fair(0);
    assert(q==seq![(Seq::<bool>::empty(),1nat)]);
    assert(q.drop_last().len()==0 && q.last()==(Seq::<bool>::empty(),1nat));
    reveal_with_fuel(measure::weight,2);
    reveal_with_fuel(measure::expectation,2);
}

/// Exact mass, including any partial trailing block or already exhausted
/// cursor. There are no fresh trial bits after initialization.
pub proof fn population<S,J,P,U,A>(z:Law<Setup<S,J>>,obs:sampling::Observer<Setup<S,J>,P,U,A>,
    n:nat,d:nat,f:spec_fn(game::Trial<State<S,J>,nat,P,U,A>)->nat)
    ensures ({
        let rows=trials(z,obs,n,d);
        &&& weight(rows)==weight(z)*weight(fair(n))
        &&& expectation(rows,f)==expectation(z,|x:Setup<S,J>|
            expectation(fair(n),|bits:Tape|f(trial(obs,x,bits,d))))
    }),
{
    let pool=sampling::tickets(z,n);
    let inputs=sampling::tickets(pool,0);
    let project=|v:(Packed<S,J>,Tape)|sampling::sample(sampler(),observer(obs),horizon(d),v.0,v.1);
    let ballot=|v:(Packed<S,J>,Tape)|f(project(v));
    let fixed=|x:Packed<S,J>|f(trial(obs,x.0,x.1,d));
    let inner=|x:Packed<S,J>|expectation(fair(0),|b:Tape|ballot((x,b)));
    game::weighted_push(inputs,project,f);
    sampling::ticket_sum(pool,0,ballot);
    assert forall|x:Packed<S,J>| #[trigger] inner(x)==fixed(x) by {
        same_observer(obs,x.0,x.1,x.1,d);
        zero_draw(|b:Tape|ballot((x,b)));
    }
    measure::agree(pool,inner,fixed);
    sampling::ticket_sum(z,n,fixed);
    sampling::ticket_weight(z,n);sampling::ticket_weight(pool,0);
    let rows=trials(z,obs,n,d);
    assert(horizon(d).bits()==0);
    assert(rows==game::pushforward(inputs,project));
    assert(expectation(rows,f)==expectation(inputs,ballot));
    assert(expectation(inputs,ballot)==expectation(pool,inner));
    assert(expectation(pool,inner)==expectation(pool,fixed));
    let nest=|x:Setup<S,J>|expectation(fair(n),|bits:Tape|fixed((x,bits)));
    let goal=|x:Setup<S,J>|expectation(fair(n),|bits:Tape|f(trial(obs,x,bits,d)));
    assert forall|x:Setup<S,J>| #[trigger] nest(x)==goal(x) by {
        assert((|bits:Tape|fixed((x,bits))) =~= (|bits:Tape|f(trial(obs,x,bits,d))));
    }
    measure::agree(z,nest,goal);
    assert(expectation(pool,fixed)==expectation(z,nest));
    zero_draw(|_:Tape|0nat);
}

/// The accepted mass of this initialized comparison, bounded by each
/// chronologically certified vote and all unresolved weight.
pub proof fn registered<S,J,P,U,A>(w:app::World<State<S,J>,(),P,U,A>,
    t:records::Table<State<S,J>,(),P,U,A>,z:Law<Setup<S,J>>,obs:sampling::Observer<Setup<S,J>,P,U,A>,
    n:nat,d:nat,e:typed::Evidence<State<S,J>,(),P,U,A>)
    requires typed::extends(w,t),
    ensures ({
        let rows=trials(z,obs,n,d);let read=|_:nat|();
        let known=|v:game::Trial<State<S,J>,nat,P,U,A>|typed::vote(t,v,read,e).unwrap_or(0);
        let unknown=|v:game::Trial<State<S,J>,nat,P,U,A>|if typed::vote(t,v,read,e).is_none(){1nat}else{0nat};
        let yes=expectation(z,|x:Setup<S,J>|expectation(fair(n),|b:Tape|known(trial(obs,x,b,d))));
        let missing=expectation(z,|x:Setup<S,J>|expectation(fair(n),|b:Tape|unknown(trial(obs,x,b,d))));
        &&& weight(rows)==weight(z)*weight(fair(n))
        &&& yes<=game::shared_bit::accepts(typed::draw_world(typed::lift(w),read),rows)<=yes+missing
    }),
{
    let rows=trials(z,obs,n,d);let read=|_:nat|();
    let known=|v:game::Trial<State<S,J>,nat,P,U,A>|typed::vote(t,v,read,e).unwrap_or(0);
    let unknown=|v:game::Trial<State<S,J>,nat,P,U,A>|if typed::vote(t,v,read,e).is_none(){1nat}else{0nat};
    typed::acceptance(w,t,rows,read,e);
    population(z,obs,n,d,known);population(z,obs,n,d,unknown);
}

}
