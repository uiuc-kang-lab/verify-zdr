//! A public ticket allocates returned bytes and unused capacity among reads.
use crate::{read_progress_forecast as r,progress_forecast as t,progress_forecast_game as game,
    isolated_counts as count,isolated_qwen as app,isolated_application as core,
    isolated_stream as st,joint as j,read_risk as risk};
use vstd::prelude::*;

verus! {
pub struct Deck { pub yes:nat,pub no:nat,pub ticket:nat }
pub open spec fn draw(s:Deck,width:nat)->(Deck,nat) decreases width {
    if width==0 || s.yes+s.no==0 {(s,0)} else {
        let skip=if s.no==0 {0nat} else {t::ways(s.yes,(s.no-1) as nat)};
        if s.no>0 && (s.yes==0 || s.ticket<skip) {
            draw(Deck{no:(s.no-1) as nat,..s},(width-1) as nat)
        } else {
            let (tail,got)=draw(Deck{yes:(s.yes-1) as nat,ticket:(s.ticket-skip) as nat,..s},(width-1) as nat);
            (tail,got+1)
        }
    }
}
proof fn zeros(s:Deck,width:nat)
    requires s.yes==0,s.ticket==0,
    ensures draw(s,width).1==0 && draw(s,width).0.yes==0 && draw(s,width).0.ticket==0,
    decreases width,
{
    if width>0 && s.no>0 {zeros(Deck{no:(s.no-1) as nat,..s},(width-1) as nat);}
}

// Embed any valid continuation ticket after a block with the requested
// counts. Use misses before hits to exhibit one ordering of the block.
proof fn prefix(y:nat,n:nat,got:nat,miss:nat,tail:nat)
    requires got<=y,miss<=n,tail<t::ways((y-got) as nat,(n-miss) as nat),
    ensures exists|k:nat| k<t::ways(y,n) && #[trigger] draw(Deck{yes:y,no:n,ticket:k},got+miss)==
        (Deck{yes:(y-got) as nat,no:(n-miss) as nat,ticket:tail},got),
    decreases got+miss,
{
    let end=Deck{yes:(y-got) as nat,no:(n-miss) as nat,ticket:tail};
    if miss>0 {
        let n1=(n-1) as nat;let m=(miss-1) as nat;
        prefix(y,n1,got,m,tail);
        let k=choose|k:nat| k<t::ways(y,n1) && #[trigger] draw(Deck{yes:y,no:n1,ticket:k},got+m)==(end,got);
        assert(draw(Deck{yes:y,no:n,ticket:k},got+miss)==(end,got));
    } else if got>0 {
        let y1=(y-1) as nat;let g=(got-1) as nat;
        prefix(y1,n,g,0,tail);
        let i=choose|i:nat| i<t::ways(y1,n) && #[trigger] draw(Deck{yes:y1,no:n,ticket:i},g)==(end,g);
        let skip=if n==0 {0nat} else {t::ways(y,(n-1) as nat)};
        let k=skip+i;
        assert(draw(Deck{yes:y,no:n,ticket:k},got+miss)==(end,got));
        assert(k<t::ways(y,n));
    } else {assert(draw(Deck{yes:y,no:n,ticket:tail},got+miss)==(end,got));}
}
proof fn exhaustion(s:Deck,width:nat)
    requires s.ticket<t::ways(s.yes,s.no),s.yes+s.no<=width,
    ensures draw(s,width)==(Deck{yes:0,no:0,ticket:0},s.yes),
    decreases width,
{
    if s.yes+s.no>0 {
        let skip=if s.no==0 {0nat} else {t::ways(s.yes,(s.no-1) as nat)};
        if s.no>0 && (s.yes==0 || s.ticket<skip) {
            exhaustion(Deck{no:(s.no-1) as nat,..s},(width-1) as nat);
        } else {
            exhaustion(Deck{yes:(s.yes-1) as nat,ticket:(s.ticket-skip) as nat,..s},(width-1) as nat);
        }
    }
}
pub open spec fn width<A,O>(q:r::Key<A,O>)->nat {count::min(r::request(q),16)}
pub open spec fn public_cut<A,O>(v:t::History<r::Key<A,O>,nat>,budget:nat)->bool decreases v.len() {
    v.len()>0 && ({
        let q=v.first().0;let w=width(q);
        w<=budget && (q.1.2==Some(true) || public_cut(v.drop_first(),(budget-w) as nat))
    })
}
proof fn sufficient<A,O>(v:t::History<r::Key<A,O>,nat>,low:nat,budget:nat)
    requires r::facts(v,low),public_cut(v,budget),
    ensures low+budget>=16,
    decreases v.len(),
{
    let (q,next)=v.first();if q.1.2!=Some(true) {sufficient(v.drop_first(),next,(budget-width(q)) as nat);}
}
// Even a stopped path without a positive cutoff can earn credit if its
// discrepancies from full reads fit the unused capacity before drainage.
pub open spec fn fits<A,O>(v:t::History<r::Key<A,O>,nat>,low:nat,n:nat)->bool decreases v.len() {
    low==16 || v.len()==0 || ({
        let (q,next)=v.first();let miss=(width(q)-(next-low)) as nat;
        next==16 || (miss<=n && fits(v.drop_first(),next,(n-miss) as nat))
    })
}
pub proof fn cutoff_credit<A,O>(v:t::History<r::Key<A,O>,nat>,low:nat,n:nat)
    requires low<=16,r::facts(v,low),public_cut(v,(16-low+n) as nat),
    ensures fits(v,low,n),
    decreases v.len(),
{
    let (q,next)=v.first();
    if next<16 {
        let budget=(16-low+n-width(q)) as nat;
        sufficient(v.drop_first(),next,budget);
        let miss=(width(q)-(next-low)) as nat;
        cutoff_credit(v.drop_first(),next,(n-miss) as nat);
    }
}
pub open spec fn follows<A,O>(s:Deck,v:t::History<r::Key<A,O>,nat>,low:nat)->bool decreases v.len() {
    v.len()==0 || ({
        let (q,next)=v.first();let (tail,got)=draw(s,width(q));
        next==low+got && follows(tail,v.drop_first(),next)
    })
}
pub proof fn zero_path<A,O>(s:Deck,v:t::History<r::Key<A,O>,nat>)
    requires r::facts(v,16),s.yes==0,s.ticket==0,
    ensures follows(s,v,16),
    decreases v.len(),
{
    if v.len()>0 {let w=width(v.first().0);zeros(s,w);zero_path(draw(s,w).0,v.drop_first());}
}
proof fn matching<A,O>(v:t::History<r::Key<A,O>,nat>,low:nat,n:nat)
    requires low<=16,r::facts(v,low),fits(v,low,n),
    ensures exists|k:nat| k<t::ways((16-low) as nat,n) &&
        #[trigger] follows(Deck{yes:(16-low) as nat,no:n,ticket:k},v,low),
    decreases v.len(),
{
    let y=(16-low) as nat;t::positive(y,n);
    if low==16 {zero_path(Deck{yes:0,no:n,ticket:0},v);}
    else if v.len()==0 {assert(follows(Deck{yes:y,no:n,ticket:0},v,low));}
    else {
        let (q,next)=v.first();let w=width(q);let got=(next-low) as nat;let miss=(w-got) as nat;
        if miss>n {
            assert(next==16);let s=Deck{yes:y,no:n,ticket:0};
            exhaustion(s,w);zero_path(draw(s,w).0,v.drop_first());assert(follows(s,v,low));
        } else {
            let n1=(n-miss) as nat;let y1=(y-got) as nat;
            matching(v.drop_first(),next,n1);
            let i=choose|i:nat| i<t::ways(y1,n1) && #[trigger] follows(Deck{yes:y1,no:n1,ticket:i},v.drop_first(),next);
            prefix(y,n,got,miss,i);
            let k=choose|k:nat| k<t::ways(y,n) && #[trigger] draw(Deck{yes:y,no:n,ticket:k},got+miss)==
                (Deck{yes:y1,no:n1,ticket:i},got);
            assert(follows(Deck{yes:y,no:n,ticket:k},v,low));
        }
    }
}
pub proof fn conserved(s:Deck,w:nat)
    requires s.ticket<t::ways(s.yes,s.no),
    ensures ({
        let (tail,got)=draw(s,w);
        &&& got+tail.yes==s.yes && tail.no<=s.no
        &&& got+(s.no-tail.no)==count::min(w,s.yes+s.no)
        &&& tail.ticket<t::ways(tail.yes,tail.no)
    }),
    decreases w,
{
    if w>0 && s.yes+s.no>0 {
        let skip=if s.no==0 {0nat} else {t::ways(s.yes,(s.no-1) as nat)};
        if s.no>0 && (s.yes==0 || s.ticket<skip) {
            conserved(Deck{no:(s.no-1) as nat,..s},(w-1) as nat);
        } else {
            conserved(Deck{yes:(s.yes-1) as nat,ticket:(s.ticket-skip) as nat,..s},(w-1) as nat);
        }
    }
}
proof fn necessary<A,O>(s:Deck,v:t::History<r::Key<A,O>,nat>,low:nat)
    requires s.yes+low==16,s.ticket<t::ways(s.yes,s.no),follows(s,v,low),
    ensures fits(v,low,s.no),
    decreases v.len(),
{
    if v.len()>0 && low<16 {
        let (q,next)=v.first();let w=width(q);let (tail,got)=draw(s,w);
        conserved(s,w);
        if next<16 {necessary(tail,v.drop_first(),next);}
    }
}

pub proof fn support<A,O>(v:t::History<r::Key<A,O>,nat>,low:nat,n:nat)
    requires low<=16,r::facts(v,low),
    ensures fits(v,low,n)==(exists|k:nat| k<t::ways((16-low) as nat,n) &&
        #[trigger] follows(Deck{yes:(16-low) as nat,no:n,ticket:k},v,low)),
{
    let y=(16-low) as nat;
    if fits(v,low,n) {matching(v,low,n);}
    else if exists|k:nat| k<t::ways(y,n) && #[trigger] follows(Deck{yes:y,no:n,ticket:k},v,low) {
        let k=choose|k:nat| k<t::ways(y,n) && #[trigger] follows(Deck{yes:y,no:n,ticket:k},v,low);
        necessary(Deck{yes:y,no:n,ticket:k},v,low);
    }
}
pub open spec fn propose<N,A,V,D>(p:j::Propose<N,A,V,D>)->j::Propose<(N,Deck),A,V,D> {
    |s:(N,Deck),a:A,c:V|p(s.0,a,c)
}
pub open spec fn publish<N,A,D,L,V,O>(b:j::Publish<N,A,D,L,V,r::Residual<O>>)
    ->j::Publish<(N,Deck),A,D,L,V,r::Row<O>> {
    |s:(N,Deck),a:A,d:D,l:L,c:V|{
        let (ms,row)=b(s.0,a,d,l,c);let (tail,got)=draw(s.1,width((a,row)));
        ((ms,tail),(got,row))
    }
}

pub proof fn replay<S,C,A,O,F,N,V,K,D,L>(w:j::World<S,C,r::Row<O>,st::Request,A>,
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,s:S,fs:F,ms:N,h:j::History<r::Row<O>>,
    low:nat,deck:Deck,lc:Seq<C>,rc:Seq<(K,V)>)
    requires game::residual(w,j::ideal(p,fun,b),env,host,s,(fs,ms),h,lc,rc),
        follows(deck,game::path(w,env,host,s,h,low,lc),low),
    ensures j::run(w,env,host,s,h,lc)==j::run(j::ideal(propose(p),fun,publish(b)),env,host,(fs,(ms,deck)),h,rc),
    decreases lc.len(),
{
    if lc.len()>0 && rc.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);
        let (next,row)=j::advance(w,host,s,h,cmd,lc[0]);
        let z=j::ideal(p,fun,b)((fs,ms),cmd.0,a,rc[0]).0;
        let more=h.push(row);let n=low+row.public.0;
        assert(game::path(w,env,host,s,h,low,lc).drop_first() =~= game::path(w,env,host,next,more,n,lc.skip(1)));
        replay(w,p,fun,b,env,host,next,z.0,z.1,more,n,draw(deck,width((a,row.public.1))).0,lc.skip(1),rc.skip(1));
    }
}

pub proof fn application<M,A,T,O,F,N,V,K,D,L>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    effect:risk::Effect<M,A,bool,T>,encode:count::Packet<bool>,done:core::Finish<bool>,addr:j::Address,
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,s:risk::Left<M>,fs:F,ms:N,
    lc:Seq<(bool,T)>,rc:Seq<(K,V)>,slack:nat)
    requires r::accounted(s,0),
        ({
            let v=game::path(r::world(app::actual(weights,plan,effect,encode,done,addr)),env,host,s,seq![],0,lc);
            public_cut(v,16+slack) || fits(v,0,slack)
        }),
        game::residual(r::world(app::actual(weights,plan,effect,encode,done,addr)),j::ideal(p,fun,b),
            env,host,s,(fs,ms),seq![],lc,rc),
    ensures ({
        let w=r::world(app::actual(weights,plan,effect,encode,done,addr));
        exists|k:nat| k<t::ways(16,slack) && j::run(w,env,host,s,seq![],lc)==
            j::run(j::ideal(propose(p),fun,publish(b)),env,host,(fs,(ms,#[trigger] initial(slack,k))),seq![],rc)
    }),
{
    let w=r::world(app::actual(weights,plan,effect,encode,done,addr));let v=game::path(w,env,host,s,seq![],0,lc);
    r::cutoff_counts(weights,plan,effect,encode,done,addr,env,host,s,seq![],0,lc);
    if public_cut(v,16+slack) {cutoff_credit(v,0,slack);}
    matching(v,0,slack);
    let k=choose|k:nat| k<t::ways(16,slack) && #[trigger] follows(Deck{yes:16,no:slack,ticket:k},v,0);
    replay(w,p,fun,b,env,host,s,fs,ms,seq![],0,initial(slack,k),lc,rc);
}
pub open spec fn initial(slack:nat,k:nat)->Deck {Deck{yes:16,no:slack,ticket:k}}

// Choose how many bytes the predictor will ever return, as well as its
// finite slack. Once the deck is exhausted every future read returns zero.
pub open spec fn variable_start(y:nat,n:nat,k:nat)->Deck {Deck{yes:y,no:n,ticket:k}}
pub open spec fn valid_match<A,O>(v:t::History<r::Key<A,O>,nat>,low:nat,s:Deck)->bool {
    low+s.yes==(if v.len()==0 {low} else {v.last().1}) && low+s.yes<=16 && s.ticket<t::ways(s.yes,s.no) && follows(s,v,low)
}
pub proof fn universal_match<A,O>(v:t::History<r::Key<A,O>,nat>,low:nat)
    requires low<=16,r::facts(v,low),
    ensures exists|s:Deck| #[trigger] valid_match(v,low,s),
    decreases v.len(),
{
    if v.len()==0 {
        assert(valid_match(v,low,variable_start(0,0,0)));
    } else {
        let (q,next)=v.first();let tail=v.drop_first();let got=(next-low) as nat;
        universal_match(tail,next);
        let s=choose|s:Deck| #[trigger] valid_match(tail,next,s);
        let w=width(q);let miss=(w-got) as nat;
        assert(got<=w);
        let y=s.yes+got;let n=s.no+miss;
        prefix(y,n,got,miss,s.ticket);
        let end=Deck{yes:(y-got) as nat,no:(n-miss) as nat,ticket:s.ticket};
        let k=choose|k:nat| k<t::ways(y,n) && #[trigger] draw(Deck{yes:y,no:n,ticket:k},got+miss)==(end,got);
        assert(end==s);
        if tail.len()>0 {assert(tail.last()==v.last());} else {assert(v.last()==v.first());}
        assert(valid_match(v,low,variable_start(y,n,k)));
    }
}
pub proof fn universal_application<M,A,T,O,F,N,V,K,D,L>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    effect:risk::Effect<M,A,bool,T>,encode:count::Packet<bool>,done:core::Finish<bool>,addr:j::Address,
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,r::Residual<O>>,
    env:j::Env<r::Row<O>,st::Request>,host:j::Host<r::Row<O>,A>,s:risk::Left<M>,fs:F,ms:N,
    lc:Seq<(bool,T)>,rc:Seq<(K,V)>)
    requires r::accounted(s,0),
        game::residual(r::world(app::actual(weights,plan,effect,encode,done,addr)),j::ideal(p,fun,b),
            env,host,s,(fs,ms),seq![],lc,rc),
    ensures ({
        let w=r::world(app::actual(weights,plan,effect,encode,done,addr));
        exists|deck:Deck| deck.yes<=16 && deck.ticket<t::ways(deck.yes,deck.no) &&
            j::run(w,env,host,s,seq![],lc)==
            j::run(j::ideal(propose(p),fun,publish(b)),env,host,(fs,(ms,deck)),seq![],rc)
    }),
{
    let w=r::world(app::actual(weights,plan,effect,encode,done,addr));let v=game::path(w,env,host,s,seq![],0,lc);
    r::cutoff_counts(weights,plan,effect,encode,done,addr,env,host,s,seq![],0,lc);
    universal_match(v,0);
    let deck=choose|deck:Deck| #[trigger] valid_match(v,0,deck);
    replay(w,p,fun,b,env,host,s,fs,ms,seq![],0,deck,lc,rc);
}
}
