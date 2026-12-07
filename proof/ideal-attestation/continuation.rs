// Compose the measured-prelude transition laws with the single-bit Noise game.
include!("coupling.rs");
#[path = "../noise-packets/length_dummy.rs"]
pub mod packet_hop;
use confined_boundary::receipt_channel_hybrid::gap;
use packet_hop::{PublicView, Visit};

verus! {
pub type Pay<S,V> = spec_fn(S,Seq<V>) -> nat;

// A public scheduler directs the prefix. Its terminal payoff can run private
// code on the retained responder. Stopping retains the mass of unused steps.
pub open spec fn evaluated<S,A,V>(own:Own<S,A,V>,schedule:Scheduler<A,V>,
    leaf:Pay<S,V>,w:nat,n:nat) -> Pay<S,V> decreases n
{
    if n==0 {leaf} else {
        let rest=evaluated(own,schedule,leaf,w,(n-1) as nat);
        |s:S,h:Seq<V>| match schedule(h) {
            None=>power(w,n)*leaf(s,h),
            Some(a)=>expectation(own(s,a),|x:Outcome<S,V>| rest(x.0,h.push(x.1))),
        }
    }
}

// Recover the historical public-only execution exactly when the terminal
// ignores the retained state and returns a Boolean indicator.
pub proof fn public_special_case<S,A,V>(own:Own<S,A,V>,schedule:Scheduler<A,V>,test:Test<V>,w:nat,n:nat)
    ensures evaluated(own,schedule,|_:S,h:Seq<V>| if test(h) {1nat} else {0},w,n)
        ==own_run(own,schedule,test,w,n),
    decreases n,
{
    let leaf=|_:S,h:Seq<V>| if test(h) {1nat} else {0};
    if n>0 {
        let m=(n-1) as nat;
        public_special_case(own,schedule,test,w,m);
        let ours=evaluated(own,schedule,leaf,w,m);let previous=own_run(own,schedule,test,w,m);
        assert forall|s:S,h:Seq<V>| #[trigger] evaluated(own,schedule,leaf,w,n)(s,h)
                ==own_run(own,schedule,test,w,n)(s,h) by {
            if let Some(a)=schedule(h) {
                let f=|x:Outcome<S,V>| ours(x.0,h.push(x.1));
                let g=|x:Outcome<S,V>| previous(x.0,h.push(x.1));
                assert(f =~= g);
            }
        }
    }
    assert(evaluated(own,schedule,leaf,w,n) =~= own_run(own,schedule,test,w,n));
}

proof fn compare<S,A,V>(k:Kernel<S,A,V>,own:Own<S,A,V>,other:Own<S,A,V>,
    schedule:Scheduler<A,V>,leaf:Pay<S,V>,w:nat,n:nat,q:nat,arm:bool)
    requires normalized(k,w),projects(k,own,arm),projects(k,other,!arm),
        forall|s:S,h:Seq<V>| #[trigger] leaf(s,h)<=q,
    ensures forall|s:S,h:Seq<V>| {
        let a=#[trigger] evaluated(own,schedule,leaf,w,n)(s,h);
        &&& a<=power(w,n)*q
        &&& a<=evaluated(other,schedule,leaf,w,n)(s,h)+q*first_difference(k,schedule,w,n)(s,h)
    },
    decreases n,
{
    if n>0 {
        let m=(n-1) as nat;
        compare(k,own,other,schedule,leaf,w,m,q,arm);
        let l=evaluated(own,schedule,leaf,w,m);
        let r=evaluated(other,schedule,leaf,w,m);
        let b=first_difference(k,schedule,w,m);
        assert forall|s:S,h:Seq<V>| {
            let a=#[trigger] evaluated(own,schedule,leaf,w,n)(s,h);
            &&& a<=power(w,n)*q
            &&& a<=evaluated(other,schedule,leaf,w,n)(s,h)+q*first_difference(k,schedule,w,n)(s,h)
        } by {
            if let Some(action)=schedule(h) {
                let d=k(s,action);
                let lv=|x:Outcome<S,V>| l(x.0,h.push(x.1));
                let rv=|x:Outcome<S,V>| r(x.0,h.push(x.1));
                let left=|row:Row<S,V>| lv(column(row,arm));
                let right=|row:Row<S,V>| rv(column(row,!arm));
                let diff=|row:Row<S,V>| if row.0==row.1 {b(row.0.0,h.push(row.0.1))} else {power(w,m)};
                let cost=|row:Row<S,V>| q*diff(row);
                assert(expectation(own(s,action),lv)==expectation(d,left));
                assert(expectation(other(s,action),rv)==expectation(d,right));
                assert forall|row:Row<S,V>| #[trigger] left(row)<=power(w,m)*q by {};
                ceiling(d,left,power(w,m)*q);
                assert(weight(d)==w);
                assert(w*(power(w,m)*q)==power(w,n)*q) by(nonlinear_arith)
                    requires power(w,n)==w*power(w,m);
                assert forall|row:Row<S,V>| #[trigger] left(row)<=right(row)+cost(row) by {
                    if row.0==row.1 {assert(column(row,arm)==row.0 && column(row,!arm)==row.0);}
                    else {assert(power(w,m)*q==q*power(w,m)) by(nonlinear_arith);}
                }
                weighted_le(d,left,right,cost);
                scale(d,diff,q);
            } else {
                assert(power(w,n)*leaf(s,h)<=power(w,n)*q) by(nonlinear_arith) requires leaf(s,h)<=q;
            }
        }
    } else {
        assert(power(w,n)==1 && 1nat*q==q && q*0nat==0);
        assert forall|s:S,h:Seq<V>| {
            let a=#[trigger] evaluated(own,schedule,leaf,w,n)(s,h);
            &&& a<=power(w,n)*q
            &&& a<=evaluated(other,schedule,leaf,w,n)(s,h)+q*first_difference(k,schedule,w,n)(s,h)
        } by {assert(first_difference(k,schedule,w,n)(s,h)==0);assert(leaf(s,h)<=q);}
    }
}

proof fn scale<X>(d:Law<X>,f:spec_fn(X)->nat,q:nat)
    ensures expectation(d,|x:X| q*f(x))==q*expectation(d,f),
    decreases d.len(),
{
    if d.len()>0 {
        let prev=d.drop_last(); let (x,w)=d.last();scale(prev,f,q);
        assert(q*expectation(d,f)==q*expectation(prev,f)+w*(q*f(x))) by(nonlinear_arith)
            requires expectation(d,f)==expectation(prev,f)+w*f(x);
    } else {assert(q*0nat==0) by(nonlinear_arith);}
}

// The public tester receives the entire prefix plus the suffix's wire and
// side observations. Only the private continuation receives the state S.
pub type Full<V,E,L> = PublicView<E,(Seq<V>,L)>;
pub type Emit<S,V,T,E,L> = spec_fn(S,Seq<V>,T)->PublicView<E,L>;
pub type Family<P,S,V,T,E,L> = spec_fn(P)->Emit<S,V,T,E,L>;
pub type Detect<V,E,L> = spec_fn(Full<V,E,L>)->bool;
pub open spec fn exposed<V,E,L>(h:Seq<V>,v:PublicView<E,L>)->Full<V,E,L> {
    PublicView{wire:v.wire,side:(h,v.side)}
}
pub proof fn full_transcript<V,E,L>(h:Seq<V>,v:PublicView<E,L>)
    ensures exposed(h,v).side.0==h,exposed(h,v).side.1==v.side,exposed(h,v).wire==v.wire,
{}

pub open spec fn payoff<S,V,T,E,L>(coins:Law<T>,emit:Emit<S,V,T,E,L>,d:Detect<V,E,L>) -> Pay<S,V> {
    |s:S,h:Seq<V>| expectation(coins,|t:T| if d(exposed(h,emit(s,h,t))) {1nat} else {0})
}
proof fn payoff_ceiling<S,V,T,E,L>(coins:Law<T>,emit:Emit<S,V,T,E,L>,d:Detect<V,E,L>)
    ensures forall|s:S,h:Seq<V>| #[trigger] payoff(coins,emit,d)(s,h)<=weight(coins),
{
    assert forall|s:S,h:Seq<V>| #[trigger] payoff(coins,emit,d)(s,h)<=weight(coins) by {
        let f=|t:T| if d(exposed(h,emit(s,h,t))) {1nat} else {0};
        assert forall|t:T| #[trigger] f(t)<=1 by {};
        ceiling(coins,f,1);
    }
}

pub struct Initial<S,V> {pub protected:S,pub history:Seq<V>}
pub type Plans<P,A,V> = spec_fn(P)->Scheduler<A,V>;
// Initial protected material is integrated independently of the adversary's
// scheduling tape; neither is fixed by a computational secrecy hypothesis.
pub open spec fn total<S,A,V,P>(starts:Law<Initial<S,V>>,plans:Law<P>,
    policy:Plans<P,A,V>,own:Own<S,A,V>,leaf:spec_fn(P)->Pay<S,V>,w:nat,n:nat)->nat {
    expectation(plans,|p:P| expectation(starts,|z:Initial<S,V>|
        evaluated(own,policy(p),leaf(p),w,n)(z.protected,z.history)))
}
pub open spec fn prefix_cost<S,A,V,P>(starts:Law<Initial<S,V>>,plans:Law<P>,
    policy:Plans<P,A,V>,k:Kernel<S,A,V>,w:nat,n:nat)->nat {
    expectation(plans,|p:P| expectation(starts,|z:Initial<S,V>|
        first_difference(k,policy(p),w,n)(z.protected,z.history)))
}
pub proof fn with_continuation<S,A,V,P,T,E,L>(starts:Law<Initial<S,V>>,plans:Law<P>,
    policy:Plans<P,A,V>,k:Kernel<S,A,V>,own:Own<S,A,V>,other:Own<S,A,V>,
    coins:Law<T>,emit:Family<P,S,V,T,E,L>,d:Detect<V,E,L>,w:nat,n:nat,arm:bool)
    requires normalized(k,w),projects(k,own,arm),projects(k,other,!arm),
    ensures ({
        let leaf=|p:P| payoff(coins,emit(p),d);
        total(starts,plans,policy,own,leaf,w,n)<=total(starts,plans,policy,other,leaf,w,n)
            + weight(coins)*prefix_cost(starts,plans,policy,k,w,n)
    }),
{
    let q=weight(coins);let leaf=|p:P| payoff(coins,emit(p),d);
    let left=|p:P| expectation(starts,|z:Initial<S,V>| evaluated(own,policy(p),leaf(p),w,n)(z.protected,z.history));
    let right=|p:P| expectation(starts,|z:Initial<S,V>| evaluated(other,policy(p),leaf(p),w,n)(z.protected,z.history));
    let cost=|p:P| expectation(starts,|z:Initial<S,V>| first_difference(k,policy(p),w,n)(z.protected,z.history));
    let scaled=|p:P| q*cost(p);
    assert forall|p:P| #[trigger] left(p)<=right(p)+scaled(p) by {
        payoff_ceiling(coins,emit(p),d);compare(k,own,other,policy(p),leaf(p),w,n,q,arm);
        let f=|z:Initial<S,V>| evaluated(own,policy(p),leaf(p),w,n)(z.protected,z.history);
        let g=|z:Initial<S,V>| evaluated(other,policy(p),leaf(p),w,n)(z.protected,z.history);
        let b=|z:Initial<S,V>| first_difference(k,policy(p),w,n)(z.protected,z.history);
        let c=|z:Initial<S,V>| q*b(z);
        assert forall|z:Initial<S,V>| #[trigger] f(z)<=g(z)+c(z) by {};
        weighted_le(starts,f,g,c);scale(starts,b,q);
    }
    weighted_le(plans,left,right,scaled);scale(plans,cost,q);
}

pub type Arm<V,E,L> = Law<Visit<E,(Seq<V>,L)>>;
pub open spec fn linked<S,A,V,P,T,E,L>(rows:Arm<V,E,L>,starts:Law<Initial<S,V>>,plans:Law<P>,
    policy:Plans<P,A,V>,ideal:Own<S,A,V>,coins:Law<T>,emit:Family<P,S,V,T,E,L>,w:nat,n:nat)->bool {
    forall|d:Detect<V,E,L>| #[trigger] packet_hop::tested(rows,d,true)
        ==total(starts,plans,policy,ideal,|p:P| payoff(coins,emit(p),d),w,n)
}

proof fn same_weight<X>(rows:Law<X>)
    ensures weight(rows)==confined_boundary::finite_oracle::weight(rows),
    decreases rows.len(),
{ if rows.len()>0 {same_weight(rows.drop_last());} }

proof fn normalized_terminal<S,A,V>(k:Kernel<S,A,V>,own:Own<S,A,V>,arm:bool,
    schedule:Scheduler<A,V>,leaf:Pay<S,V>,q:nat,w:nat,n:nat)
    requires normalized(k,w),projects(k,own,arm),forall|s:S,h:Seq<V>| #[trigger] leaf(s,h)==q,
    ensures forall|s:S,h:Seq<V>| #[trigger] evaluated(own,schedule,leaf,w,n)(s,h)==power(w,n)*q,
    decreases n,
{
    if n>0 {
        let m=(n-1) as nat;
        normalized_terminal(k,own,arm,schedule,leaf,q,w,m);
        let next=evaluated(own,schedule,leaf,w,m);
        assert forall|s:S,h:Seq<V>| #[trigger] evaluated(own,schedule,leaf,w,n)(s,h)==power(w,n)*q by {
            if let Some(a)=schedule(h) {
                let f=|x:Outcome<S,V>| next(x.0,h.push(x.1));
                let g=|r:Row<S,V>| f(column(r,arm));
                assert forall|r:Row<S,V>| #[trigger] g(r)==power(w,m)*q by {};
                finite_oracle::constant(k(s,a),g,power(w,m)*q);
                assert(expectation(own(s,a),f)==expectation(k(s,a),g));
                assert(weight(k(s,a))==w);
                assert(power(w,n)*q==w*(power(w,m)*q)) by(nonlinear_arith)
                    requires power(w,n)==w*power(w,m);
            }
        }
    } else {
        assert(power(w,n)==1 && 1nat*q==q);
        assert forall|s:S,h:Seq<V>| #[trigger] evaluated(own,schedule,leaf,w,n)(s,h)==power(w,n)*q by {
            assert(leaf(s,h)==q);
        }
    }
}

pub open spec fn mass<S,V,P,T>(starts:Law<Initial<S,V>>,plans:Law<P>,coins:Law<T>,w:nat,n:nat)->nat {
    weight(plans)*(weight(starts)*(power(w,n)*weight(coins)))
}

proof fn all_visits<V,E,L>(rows:Arm<V,E,L>,arm:bool)
    ensures packet_hop::tested(rows,|_:Full<V,E,L>| true,arm)==weight(rows),
{
    let yes=|_:Full<V,E,L>| true;
    let f=|x:Visit<E,(Seq<V>,L)>| if yes(if arm {x.deployed} else {x.game}) {1nat} else {0};
    assert forall|x:Visit<E,(Seq<V>,L)>| #[trigger] f(x)==1 by {};
    confined_boundary::finite_oracle::constant(rows,f,1);
    assert(packet_hop::tested(rows,yes,arm)==confined_boundary::finite_oracle::expectation(rows,f));
    same_weight(rows);
}

proof fn marginal_mass<S,A,V,P,T,E,L>(k:Kernel<S,A,V>,rows:Arm<V,E,L>,starts:Law<Initial<S,V>>,
    plans:Law<P>,policy:Plans<P,A,V>,ideal:Own<S,A,V>,coins:Law<T>,emit:Family<P,S,V,T,E,L>,w:nat,n:nat)
    requires normalized(k,w),projects(k,ideal,false),linked(rows,starts,plans,policy,ideal,coins,emit,w,n),
    ensures weight(rows)==mass(starts,plans,coins,w,n),
{
    let accept:Detect<V,E,L>=|_:Full<V,E,L>| true;
    let q=weight(coins);let per=power(w,n)*q;
    let leaf=|p:P| payoff(coins,emit(p),accept);
    let f=|p:P| expectation(starts,|z:Initial<S,V>| evaluated(ideal,policy(p),leaf(p),w,n)(z.protected,z.history));
    assert forall|p:P| #[trigger] f(p)==weight(starts)*per by {
        assert forall|s:S,h:Seq<V>| #[trigger] payoff(coins,emit(p),accept)(s,h)==q by {
            let yes=|t:T| if accept(exposed(h,(emit(p))(s,h,t))) {1nat} else {0};
            finite_oracle::constant(coins,yes,1);
        }
        normalized_terminal(k,ideal,false,policy(p),leaf(p),q,w,n);
        let g=|z:Initial<S,V>| evaluated(ideal,policy(p),leaf(p),w,n)(z.protected,z.history);
        assert forall|z:Initial<S,V>| #[trigger] g(z)==per by {};
        finite_oracle::constant(starts,g,per);
    }
    finite_oracle::constant(plans,f,weight(starts)*per);
    all_visits(rows,true);
    assert(total(starts,plans,policy,ideal,leaf,w,n)==expectation(plans,f));
    assert(packet_hop::tested(rows,accept,true)==total(starts,plans,policy,ideal,leaf,w,n));
    same_weight(rows);
}

pub type SharedGame<V,E,L> = spec_fn(bool)->Law<Full<V,E,L>>;
pub open spec fn game_pass<V,E,L>(views:Law<Full<V,E,L>>,d:Detect<V,E,L>)->nat {
    expectation(views,|v:Full<V,E,L>| if d(v) {1nat} else {0})
}
pub open spec fn game_marginal<V,E,L>(rows:Arm<V,E,L>,views:Law<Full<V,E,L>>)->bool {
    forall|d:Detect<V,E,L>| #[trigger] packet_hop::tested(rows,d,false)==game_pass(views,d)
}
proof fn game_mass<V,E,L>(rows:Arm<V,E,L>,views:Law<Full<V,E,L>>)
    requires game_marginal(rows,views),
    ensures weight(views)==weight(rows),
{
    let accept:Detect<V,E,L>=|_:Full<V,E,L>| true;
    let yes=|v:Full<V,E,L>| if accept(v) {1nat} else {0};
    finite_oracle::constant(views,yes,1);
    all_visits(rows,false);
    assert(game_pass(views,accept)==expectation(views,yes));
    assert(packet_hop::tested(rows,accept,false)==game_pass(views,accept));
    same_weight(rows);
}
proof fn positive_power(w:nat,n:nat)
    requires w>0,
    ensures power(w,n)>0,
    decreases n,
{
    if n>0 {let m=(n-1) as nat;positive_power(w,m);
        assert(w*power(w,m)>0) by(nonlinear_arith) requires w>0,power(w,m)>0;}
}

pub proof fn measured_noise<S,A,V,P,T,E,L>(starts:Law<Initial<S,V>>,plans:Law<P>,
    policy:Plans<P,A,V>,k:Kernel<S,A,V>,device:Own<S,A,V>,ideal:Own<S,A,V>,
    coins:Law<T>,payload:Family<P,S,V,T,E,L>,dummy:Family<P,S,V,T,E,L>,d:Detect<V,E,L>,
    left:Arm<V,E,L>,right:Arm<V,E,L>,game:SharedGame<V,E,L>,w:nat,n:nat,eps:nat)
    requires normalized(k,w), projects(k,device,true),projects(k,ideal,false),
        weight(starts)>0,weight(plans)>0,weight(coins)>0,
        linked(left,starts,plans,policy,ideal,coins,payload,w,n),
        linked(right,starts,plans,policy,ideal,coins,dummy,w,n),
        game_marginal(left,game(true)),game_marginal(right,game(false)),
        ({
            let m=mass(starts,plans,coins,w,n);
            let x=game_pass(game(true),d);let y=game_pass(game(false),d);
            &&& confined_boundary::receipt_channel_hybrid::guess(x,y,m)
                <=confined_boundary::receipt_channel_hybrid::guess(y,x,m)+2*eps
            &&& confined_boundary::receipt_channel_hybrid::guess(y,x,m)
                <=confined_boundary::receipt_channel_hybrid::guess(x,y,m)+2*eps
        }),
    ensures mass(starts,plans,coins,w,n)>0,
        weight(game(true))==mass(starts,plans,coins,w,n),
        weight(game(false))==mass(starts,plans,coins,w,n),
        gap(total(starts,plans,policy,device,|p:P| payoff(coins,payload(p),d),w,n),
                total(starts,plans,policy,ideal,|p:P| payoff(coins,dummy(p),d),w,n))
        <=weight(coins)*prefix_cost(starts,plans,policy,k,w,n)
            +packet_hop::mis(left)+eps+packet_hop::mis(right),
{
    with_continuation(starts,plans,policy,k,device,ideal,coins,payload,d,w,n,true);
    with_continuation(starts,plans,policy,k,ideal,device,coins,payload,d,w,n,false);
    marginal_mass(k,left,starts,plans,policy,ideal,coins,payload,w,n);
    marginal_mass(k,right,starts,plans,policy,ideal,coins,dummy,w,n);
    game_mass(left,game(true));game_mass(right,game(false));
    same_weight(left);same_weight(right);
    positive_power(w,n);
    assert(mass(starts,plans,coins,w,n)>0) by(nonlinear_arith)
        requires mass(starts,plans,coins,w,n)==weight(plans)*(weight(starts)*(power(w,n)*weight(coins))),
            weight(starts)>0,weight(plans)>0,weight(coins)>0,power(w,n)>0;
    assert(packet_hop::tested(left,d,false)==game_pass(game(true),d));
    assert(packet_hop::tested(right,d,false)==game_pass(game(false),d));
    packet_hop::computational_hop(left,right,d,eps);
}

// An explicit bounded suffix controller. It sees its tape-selected policy and
// public observations. The private device step alone receives the responder.
pub type LivePolicy<A,V,E,L> = spec_fn(Seq<V>,PublicView<E,Seq<L>>)->Option<A>;
pub type SecretStep<S,A,T,E,L> = spec_fn(S,A,T)->(S,PublicView<E,Seq<L>>);
pub open spec fn drive<S,A,V,T,E,L>(schedule:LivePolicy<A,V,E,L>,step:SecretStep<S,A,T,E,L>,
    s:S,h:Seq<V>,tape:Seq<T>,visible:PublicView<E,Seq<L>>)->PublicView<E,Seq<L>>
    decreases tape.len(),
{
    if tape.len()==0 {visible} else {
        match schedule(h,visible) {
            None => visible,
            Some(a)=>{
                let (next,v)=step(s,a,tape[0]);
                drive(schedule,step,next,h,tape.skip(1),
                    PublicView{wire:visible.wire+v.wire,side:visible.side+v.side})
            }
        }
    }
}
pub open spec fn bounded_driver<S,A,V,T,E,L>(schedule:LivePolicy<A,V,E,L>,step:SecretStep<S,A,T,E,L>)
    ->Emit<S,V,Seq<T>,E,Seq<L>> {
    |s:S,h:Seq<V>,tape:Seq<T>| drive(schedule,step,s,h,tape,PublicView{wire:Seq::empty(),side:Seq::empty()})
}
pub proof fn retains_progress<S,A,V,T,E,L>(schedule:LivePolicy<A,V,E,L>,step:SecretStep<S,A,T,E,L>,
    s:S,h:Seq<V>,tape:Seq<T>,visible:PublicView<E,Seq<L>>)
    ensures ({let end=drive(schedule,step,s,h,tape,visible);
        &&& visible.wire.is_prefix_of(end.wire) && visible.side.is_prefix_of(end.side)
        &&& (schedule(h,visible) is None || tape.len()==0) ==> end==visible
    }),
    decreases tape.len(),
{
    if tape.len()>0 {
        if let Some(a)=schedule(h,visible) {
            let (next,v)=step(s,a,tape[0]);
            let joined=PublicView{wire:visible.wire+v.wire,side:visible.side+v.side};
            retains_progress(schedule,step,next,h,tape.skip(1),joined);
            let end=drive(schedule,step,s,h,tape,visible);
            assert forall|i:int| 0<=i<visible.wire.len() implies #[trigger] end.wire[i]==visible.wire[i] by {
                assert(visible.wire[i]==joined.wire[i]);
            }
            assert forall|i:int| 0<=i<visible.side.len() implies #[trigger] end.side[i]==visible.side[i] by {
                assert(visible.side[i]==joined.side[i]);
            }
        }
    }
}

proof fn first_difference_range<S,A,V>(k:Kernel<S,A,V>,policy:Scheduler<A,V>,w:nat,n:nat)
    requires normalized(k,w),
    ensures forall|s:S,h:Seq<V>| #[trigger] first_difference(k,policy,w,n)(s,h)<=power(w,n),
    decreases n,
{
    if n>0 {
        let m=(n-1) as nat;first_difference_range(k,policy,w,m);
        let rest=first_difference(k,policy,w,m);
        assert forall|s:S,h:Seq<V>| #[trigger] first_difference(k,policy,w,n)(s,h)<=power(w,n) by {
            if let Some(a)=policy(h) {
                let f=|r:Row<S,V>| if r.0==r.1 {rest(r.0.0,h.push(r.0.1))} else {power(w,m)};
                assert forall|r:Row<S,V>| #[trigger] f(r)<=power(w,m) by {};
                ceiling(k(s,a),f,power(w,m));
                assert(weight(k(s,a))==w);
            }
        }
    }
}

pub proof fn cap_over_initial_laws<S,A,V,P>(starts:Law<Initial<S,V>>,plans:Law<P>,policy:Plans<P,A,V>,
    k:Kernel<S,A,V>,w:nat,n:nat,cap:nat)
    requires normalized(k,w),forall|s:S,a:A| mismatch(#[trigger] k(s,a))<=cap,
    ensures prefix_cost(starts,plans,policy,k,w,n)<=weight(plans)*(weight(starts)*allowance(w,cap,n)),
        prefix_cost(starts,plans,policy,k,w,n)<=weight(plans)*(weight(starts)*power(w,n)),
{
    let b=if power(w,n)<allowance(w,cap,n) {power(w,n)} else {allowance(w,cap,n)};
    let f=|p:P| expectation(starts,|z:Initial<S,V>| first_difference(k,policy(p),w,n)(z.protected,z.history));
    assert forall|p:P| #[trigger] f(p)<=weight(starts)*b by {
        capped(k,policy(p),w,cap,n);first_difference_range(k,policy(p),w,n);
        let g=|z:Initial<S,V>| first_difference(k,policy(p),w,n)(z.protected,z.history);
        assert forall|z:Initial<S,V>| #[trigger] g(z)<=b by {};
        ceiling(starts,g,b);
    }
    ceiling(plans,f,weight(starts)*b);
    assert(weight(plans)*(weight(starts)*b)<=weight(plans)*(weight(starts)*power(w,n))
        && weight(plans)*(weight(starts)*b)<=weight(plans)*(weight(starts)*allowance(w,cap,n)))
        by(nonlinear_arith) requires b<=power(w,n),b<=allowance(w,cap,n);
}

// Same visible first byte, different retained bit. The same suffix uses the
// bit to produce an observable, so equality of visible prefix bytes has zero
// cost while the actual continuation has maximal distinguishing advantage.
pub proof fn retained_state_counterexample()
    ensures ({
        let l:Own<bool,(),u8>=|_:bool,_:()| seq![((false,7u8),1nat)];
        let r:Own<bool,(),u8>=|_:bool,_:()| seq![((true,7u8),1nat)];
        let sched:Scheduler<(),u8>=|_:Seq<u8>| Some(());
        let emit:Emit<bool,u8,(),bool,()>=|secret:bool,_:Seq<u8>,_:()| PublicView{wire:seq![secret],side:()};
        let d:Detect<u8,bool,()>=|v:Full<u8,bool,()>| v.wire.len()>0 && v.wire[0];
        let leaf=payoff(seq![((),1nat)],emit,d);
        &&& l(false,())[0].0.1==r(false,())[0].0.1
        &&& evaluated(l,sched,leaf,1,1)(false,Seq::empty())==0
        &&& evaluated(r,sched,leaf,1,1)(false,Seq::empty())==1
    }),
{
    let c=seq![((),1nat)];
    let x=seq![((false,7u8),1nat)];let y=seq![((true,7u8),1nat)];
    assert(c.len()==1 && c.last()==((),1nat) && c.drop_last().len()==0);
    assert(x.len()==1 && x.last()==((false,7u8),1nat) && x.drop_last().len()==0);
    assert(y.len()==1 && y.last()==((true,7u8),1nat) && y.drop_last().len()==0);
    reveal_with_fuel(expectation,3);reveal_with_fuel(evaluated,2);
}

// A hidden uniform key makes K and !K exactly equal in distribution for all
// public tests. Fixing the key to false makes their bit outputs disjoint.
pub proof fn conditioning_counterexample(d:spec_fn(bool)->bool)
    ensures ({
        let keys=seq![(false,1nat),(true,1nat)];
        let fixed=seq![(false,1nat)];
        &&& expectation(keys,|k:bool| if d(k) {1nat} else {0})
            ==expectation(keys,|k:bool| if d(!k) {1nat} else {0})
        &&& expectation(fixed,|k:bool| if k {1nat} else {0})==0
        &&& expectation(fixed,|k:bool| if !k {1nat} else {0})==1
    }),
{
    let keys=seq![(false,1nat),(true,1nat)];let fixed=seq![(false,1nat)];
    assert(keys.len()==2 && keys.last()==(true,1nat) && keys.drop_last() =~= fixed);
    assert(fixed.len()==1 && fixed.last()==(false,1nat) && fixed.drop_last().len()==0);
    reveal_with_fuel(expectation,3);
}
}
