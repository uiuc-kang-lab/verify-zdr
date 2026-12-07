//! Forecast zero and positive read amounts on public read opportunities.
use crate::{read_length_forecast as lengths,progress_forecast as t,progress_forecast_game as game,
    isolated_counts as count,isolated_qwen as app,isolated_application as core,
    isolated_stream as st,joint as j,read_risk as risk};
use vstd::prelude::*;

verus! {
pub type Residual<O>=(O,Option<(nat,nat)>,Option<bool>,bool);
pub type Row<O>=(nat,Residual<O>);
pub type Key<A,O>=(A,Residual<O>);
pub open spec fn split<O>(row:app::FullRow<O>)->Row<O> {
    let (got,(o,read,cut,present))=lengths::split(row);
    (got,(o,match read {Some((req,t,_))=>Some((req,t)),None=>None},cut,present))
}
pub open spec fn expand<O>(bit:Option<bool>,row:Row<O>)->(Option<bool>,app::FullRow<O>) {
    let (got,(o,read,cut,present))=row;
    lengths::expand(bit,(got,(o,match read {Some((req,t))=>Some((req,t,got>0)),None=>None},cut,present)))
}
pub proof fn decoder<O>(bit:Option<bool>,row:app::FullRow<O>)
    ensures expand(bit,split(row))==lengths::expand(bit,lengths::split(row)),
{}
pub open spec fn world<S,C,A,O>(w:j::World<S,C,app::FullRow<O>,st::Request,A>)
    ->j::World<S,C,Row<O>,st::Request,A> {
    |s:S,u:st::Request,a:A,c:C|{let (next,row,private)=w(s,u,a,c);(next,split(row),private)}
}
pub open spec fn request<A,O>(q:Key<A,O>)->nat {
    match q.1.1 {Some((r,_))=>r,None=>0}
}
pub open spec fn reads<A,O>(h:t::History<Key<A,O>,nat>)->nat decreases h.len() {
    if h.len()==0 {0} else {reads(h.drop_last())+if request(h.last().0)>0 {1nat} else {0nat}}
}
pub open spec fn slots(horizon:nat,seen:nat)->nat {
    if seen<horizon {(horizon-seen) as nat} else {0}
}
pub open spec fn cap<A,O>(horizon:nat)->t::Capacity<Key<A,O>,nat> {
    |h:t::History<Key<A,O>,nat>|t::ways((16-t::last_count(h)) as nat,slots(horizon,reads(h)))
}
pub open spec fn menu<A,O>(horizon:nat,finish:bool)->t::Menu<Key<A,O>,nat> {
    |h:t::History<Key<A,O>,nat>,q:Key<A,O>| {
        let low=t::last_count(h);
        let n=if reads(h)<horizon {count::min(request(q),(16-low) as nat)} else {0nat};
        if finish && reads(h)==horizon {seq![low+count::min(request(q),(16-low) as nat)]}
        else {t::all_counts(low,low+n)}
    }
}
proof fn push_reads<A,O>(h:t::History<Key<A,O>,nat>,q:Key<A,O>,r:nat)
    ensures reads(h.push((q,r)))==reads(h)+if request(q)>0 {1nat} else {0nat},
{assert(h.push((q,r)).drop_last() =~= h);}

// Compare the truncated menu to the complete counting menu with the same
// number of remaining read opportunities.
proof fn span_prefix<A,O>(h:t::History<Key<A,O>,nat>,q:Key<A,O>,horizon:nat,rows:Seq<nat>,n:nat)
    requires reads(h)<horizon,request(q)>0,n<=rows.len(),
    ensures ({
        let shadow=Seq::<(Key<A,O>,nat)>::new(reads(h),|i:int|(q,0nat));
        t::span(h,q,rows.take(n as int),cap(horizon))<=t::span(shadow,q,rows,t::capacity(16,horizon))
    }),decreases rows.len(),
{
    if rows.len()>0 {
        let prev=rows.drop_last();
        if n==rows.len() {
            span_prefix(h,q,horizon,prev,(n-1) as nat);
            assert(prev.take(prev.len() as int) =~= prev);
            assert(rows.take(n as int) =~= rows);
            push_reads(h,q,rows.last());
        } else {
            span_prefix(h,q,horizon,prev,n);
            assert(rows.take(n as int) =~= prev.take(n as int));
        }
    } else {assert(rows.take(0) =~= rows);}
}
proof fn step<A,O>(h:t::History<Key<A,O>,nat>,q:Key<A,O>,horizon:nat,got:nat,finish:bool)
    requires t::last_count(h)+got<=16,got<=request(q),
        if finish && reads(h)==horizon {got==count::min(request(q),(16-t::last_count(h)) as nat)}
        else {got>0 ==> reads(h)<horizon},
    ensures ({
        let rows=menu(horizon,finish)(h,q);
        &&& rows.no_duplicates() && rows.contains(t::last_count(h)+got)
        &&& t::span(h,q,rows,cap(horizon))<=cap(horizon)(h)
    }),
{
    let low=t::last_count(h);let rows=menu(horizon,finish)(h,q);
    if finish && reads(h)==horizon {assert(rows[0]==low+got);} else {
        assert(got<rows.len());assert(rows[got as int]==low+got);
    }
    assert(rows.contains(low+got));
    assert forall|i:int,j:int| 0<=i<j<rows.len() implies #[trigger] rows[i]!=#[trigger] rows[j] by {};
    if request(q)>0 && reads(h)<horizon {
        let all=t::all_counts(low,16);
        let shadow=Seq::<(Key<A,O>,nat)>::new(reads(h),|i:int|(q,0nat));
        assert(all.take(rows.len() as int) =~= rows);
        span_prefix(h,q,horizon,all,rows.len());
        t::count_span(shadow,q,low,16,horizon);
        assert(t::span(h,q,rows,cap(horizon))<=cap(horizon)(h));
    } else {
        assert(rows =~= seq![low+got]);assert(rows.drop_last() =~= Seq::<nat>::empty());
        push_reads(h,q,low+got);
        assert(rows.last()==low+got);
        assert(t::last_count(h.push((q,low+got)))==low+got);
        assert(slots(horizon,reads(h.push((q,low+got))))==slots(horizon,reads(h)));
        assert(cap(horizon)(h.push((q,low+got)))==cap(horizon)(h));
        reveal_with_fuel(t::span,2);
    }
}

// A late read may occur arbitrarily often. Charge a path only if it
// actually returns positive bytes beyond the predictor's chosen horizon.
pub open spec fn in_window<A,O>(seen:nat,v:t::History<Key<A,O>,nat>,low:nat,horizon:nat,finish:bool)->bool
    decreases v.len(),
{
    v.len()==0 || ({
        let (q,next)=v.first();
        (if finish && seen==horizon {next==low+count::min(request(q),(16-low) as nat)}
         else {next>low ==> seen<horizon}) && in_window(seen+if request(q)>0 {1nat} else {0nat},
            v.drop_first(),next,horizon,finish)
    })
}
pub proof fn finite_window<A,O>(seen:nat,v:t::History<Key<A,O>,nat>,low:nat,horizon:nat)
    requires seen+v.len()<=horizon,
    ensures in_window(seen,v,low,horizon,false),
    decreases v.len(),
{
    if v.len()>0 {
        let (q,next)=v.first();
        finite_window(seen+if request(q)>0 {1nat} else {0nat},v.drop_first(),next,horizon);
    }
}

proof fn covered<M,A,T,O>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    effect:risk::Effect<M,A,bool,T>,encode:count::Packet<bool>,done:core::Finish<bool>,addr:j::Address,
    env:j::Env<Row<O>,st::Request>,host:j::Host<Row<O>,A>,s:risk::Left<M>,h:j::History<Row<O>>,
    past:t::History<Key<A,O>,nat>,coins:Seq<(bool,T)>,horizon:nat,finish:bool)
    requires t::last_count(past)<=16,count::fits_budget(count::remaining(s.0.machine.1),(16-t::last_count(past)) as nat),
        in_window(reads(past),game::path(world(app::actual(weights,plan,effect,encode,done,addr)),
            env,host,s,h,t::last_count(past),coins),t::last_count(past),horizon,finish),
    ensures t::covered(past,game::path(world(app::actual(weights,plan,effect,encode,done,addr)),
        env,host,s,h,t::last_count(past),coins),menu(horizon,finish),cap(horizon)),
    decreases coins.len(),
{
    let w=world(app::actual(weights,plan,effect,encode,done,addr));let low=t::last_count(past);
    t::positive((16-low) as nat,slots(horizon,reads(past)));
    if coins.len()>0 && env(h).is_some() {
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let c=coins[0];
        let (next,row)=j::advance(w,host,s,h,cmd,c);let q=(a,row.public.1);let got=row.public.0;
        let alt=risk::perturbed(plan,effect,s.0,cmd.0.0,c);
        let io=alt(s.0.machine.0,s.0.latch,a,c.1).1.observation.1;
        count::count_step(s.0.machine.1,io,encode(s.0.worker,cmd.0.0,c.0));
        count::budget_step(count::remaining(s.0.machine.1),io,(16-low) as nat);
        let v=game::path(w,env,host,s,h,low,coins);
        let tail=game::path(w,env,host,next,h.push(row),low+got,coins.skip(1));
        assert(v.drop_first() =~= tail);
        step(past,q,horizon,got,finish);push_reads(past,q,low+got);
        covered(weights,plan,effect,encode,done,addr,env,host,next,h.push(row),
            past.push((q,low+got)),coins.skip(1),horizon,finish);
    }
}

pub proof fn application<M,A,T,O,F,N,V,K,D,L>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    effect:risk::Effect<M,A,bool,T>,encode:count::Packet<bool>,done:core::Finish<bool>,addr:j::Address,
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,Residual<O>>,
    env:j::Env<Row<O>,st::Request>,host:j::Host<Row<O>,A>,s:risk::Left<M>,fs:F,ms:N,
    lc:Seq<(bool,T)>,rc:Seq<(K,V)>,horizon:nat,finish:bool)
    requires count::fits_budget(count::remaining(s.0.machine.1),16),
        in_window(0,game::path(world(app::actual(weights,plan,effect,encode,done,addr)),env,host,s,seq![],0,lc),0,horizon,finish),
        game::residual(world(app::actual(weights,plan,effect,encode,done,addr)),j::ideal(p,fun,b),
            env,host,s,(fs,ms),seq![],lc,rc),
    ensures ({
        let w=world(app::actual(weights,plan,effect,encode,done,addr));
        let start=Seq::<((A,Residual<O>),nat)>::empty();
        let a=menu(horizon,finish);let cap=cap(horizon);
        let v=game::path(w,env,host,s,seq![],0,lc);
        let first=t::base(start,v,a,cap);
        &&& cap(v)>0 && first+cap(v)<=t::ways(16,horizon)
        &&& forall|i:nat| i<cap(v) ==> j::run(w,env,host,s,seq![],lc)==
            j::run(j::ideal(game::propose(p),fun,game::publish(b,a,cap)),env,host,
                (fs,(ms,start,#[trigger] game::offset(first,i))),seq![],rc)
    }),
{
    let w=world(app::actual(weights,plan,effect,encode,done,addr));
    let start=Seq::<((A,Residual<O>),nat)>::empty();
    let a=menu(horizon,finish);let cap=cap(horizon);
    let v=game::path(w,env,host,s,seq![],0,lc);let first=t::base(start,v,a,cap);
    covered(weights,plan,effect,encode,done,addr,env,host,s,seq![],start,lc,horizon,finish);
    assert(start+v =~= v);t::positive((16-t::last_count(v)) as nat,slots(horizon,reads(v)));
    t::matching_block(start,v,a,cap,(cap(v)-1) as nat);
    assert forall|i:nat| i<cap(v) implies j::run(w,env,host,s,seq![],lc)==
        j::run(j::ideal(game::propose(p),fun,game::publish(b,a,cap)),env,host,
            (fs,(ms,start,#[trigger] game::offset(first,i))),seq![],rc) by {
        t::matching_block(start,v,a,cap,i);
        game::replay(w,p,fun,b,env,host,s,fs,ms,seq![],start,first+i,a,cap,lc,rc);
    }
}

// A successful cutoff requires a completed local receipt. That receipt
// can be acquired only after the single offered body has drained.
pub open spec fn accounted<M>(s:risk::Left<M>,low:nat)->bool {
    low<=16 && (s.0.worker.receipt ==> low==16) &&
    match count::remaining(s.0.machine.1) {
        count::State::Waiting=>low==0,
        count::State::Body(left)=>low+left==16,
        count::State::Closed=>true,
    }
}
pub open spec fn facts<A,O>(v:t::History<Key<A,O>,nat>,low:nat)->bool decreases v.len() {
    v.len()==0 || ({
        let (q,next)=v.first();
        &&& low<=next<=16 && next<=low+request(q)
        &&& q.1.2==Some(true) ==> next==16
        &&& facts(v.drop_first(),next)
    })
}
pub proof fn cutoff_counts<M,A,T,O>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    effect:risk::Effect<M,A,bool,T>,encode:count::Packet<bool>,done:core::Finish<bool>,addr:j::Address,
    env:j::Env<Row<O>,st::Request>,host:j::Host<Row<O>,A>,s:risk::Left<M>,h:j::History<Row<O>>,
    low:nat,coins:Seq<(bool,T)>)
    requires accounted(s,low),
    ensures facts(game::path(world(app::actual(weights,plan,effect,encode,done,addr)),
        env,host,s,h,low,coins),low),
    decreases coins.len(),
{
    if coins.len()>0 && env(h).is_some() {
        let w=world(app::actual(weights,plan,effect,encode,done,addr));
        let cmd=env(h).unwrap();let a=host(j::host_history(h),cmd.1);let c=coins[0];
        let (next,row)=j::advance(w,host,s,h,cmd,c);let got=row.public.0;
        let alt=risk::perturbed(plan,effect,s.0,cmd.0.0,c);
        let io=alt(s.0.machine.0,s.0.latch,a,c.1).1.observation.1;
        count::count_step(s.0.machine.1,io,encode(s.0.worker,cmd.0.0,c.0));
        count::budget_step(count::remaining(s.0.machine.1),io,(16-low) as nat);
        assert(accounted(next,low+got));
        let v=game::path(w,env,host,s,h,low,coins);
        assert(v.drop_first() =~= game::path(w,env,host,next,h.push(row),low+got,coins.skip(1)));
        cutoff_counts(weights,plan,effect,encode,done,addr,env,host,next,h.push(row),low+got,coins.skip(1));
    }
}

// This evidence uses only the existing cutoff bit and request sizes. The
// ticket publisher never consults a future row or this qualification test.
pub open spec fn early_cut<A,O>(v:t::History<Key<A,O>,nat>,seen:nat,limit:nat)->bool
    decreases v.len(),
{
    v.len()>0 && ({
        let q=v.first().0;let after=seen+if request(q)>0 {1nat} else {0nat};
        after<=limit && (q.1.2==Some(true) || early_cut(v.drop_first(),after,limit))
    })
}
proof fn at_limit<A,O>(v:t::History<Key<A,O>,nat>,low:nat,limit:nat)
    requires facts(v,low),early_cut(v,limit,limit),
    ensures low==16,
    decreases v.len(),
{
    if v.first().0.1.2!=Some(true) {at_limit(v.drop_first(),low,limit);}
}
pub proof fn qualified_window<A,O>(v:t::History<Key<A,O>,nat>,low:nat,seen:nat,free:nat)
    requires facts(v,low),low==16 || early_cut(v,seen,free+1),
    ensures in_window(seen,v,low,free,true),
    decreases v.len(),
{
    if v.len()>0 {
        let (q,next)=v.first();
        let after=seen+if request(q)>0 {1nat} else {0nat};
        if next<16 && after==free+1 {
            at_limit(v.drop_first(),next,free+1);
        }
        qualified_window(v.drop_first(),next,after,free);
    }
}

pub proof fn cutoff_application<M,A,T,O,F,N,V,K,D,L>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    effect:risk::Effect<M,A,bool,T>,encode:count::Packet<bool>,done:core::Finish<bool>,addr:j::Address,
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,Residual<O>>,
    env:j::Env<Row<O>,st::Request>,host:j::Host<Row<O>,A>,s:risk::Left<M>,fs:F,ms:N,
    lc:Seq<(bool,T)>,rc:Seq<(K,V)>,horizon:nat)
    requires accounted(s,0),
        early_cut(game::path(world(app::actual(weights,plan,effect,encode,done,addr)),env,host,s,seq![],0,lc),0,horizon+1),
        game::residual(world(app::actual(weights,plan,effect,encode,done,addr)),j::ideal(p,fun,b),
            env,host,s,(fs,ms),seq![],lc,rc),
    ensures ({
        let w=world(app::actual(weights,plan,effect,encode,done,addr));
        let start=Seq::<((A,Residual<O>),nat)>::empty();
        let a=menu(horizon,true);let cap=cap(horizon);
        let v=game::path(w,env,host,s,seq![],0,lc);
        let first=t::base(start,v,a,cap);
        &&& cap(v)>0 && first+cap(v)<=t::ways(16,horizon)
        &&& forall|i:nat| i<cap(v) ==> j::run(w,env,host,s,seq![],lc)==
            j::run(j::ideal(game::propose(p),fun,game::publish(b,a,cap)),env,host,
                (fs,(ms,start,#[trigger] game::offset(first,i))),seq![],rc)
    }),
{
    let w=world(app::actual(weights,plan,effect,encode,done,addr));
    let v=game::path(w,env,host,s,seq![],0,lc);
    cutoff_counts(weights,plan,effect,encode,done,addr,env,host,s,seq![],0,lc);
    qualified_window(v,0,0,horizon);
    application(weights,plan,effect,encode,done,addr,p,fun,b,env,host,s,fs,ms,lc,rc,horizon,true);
}

// Each request can contribute at most 16 bytes. If those capacities
// aggregate to at most 16 when the existing cutoff succeeds, every read
// through that cutoff must have reached its own capacity.
pub open spec fn tight_cut<A,O>(v:t::History<Key<A,O>,nat>,used:nat)->bool decreases v.len() {
    v.len()>0 && ({
        let q=v.first().0;let after=used+count::min(request(q),16);
        after<=16 && (q.1.2==Some(true) || tight_cut(v.drop_first(),after))
    })
}

proof fn no_slack<A,O>(v:t::History<Key<A,O>,nat>,low:nat,used:nat)
    requires facts(v,low),tight_cut(v,used),low<=used,
    ensures low==used,
    decreases v.len(),
{
    let (q,next)=v.first();let after=used+count::min(request(q),16);
    if q.1.2!=Some(true) {no_slack(v.drop_first(),next,after);}
}

pub open spec fn full_menu<A,O>()->t::Menu<Key<A,O>,nat> {
    |h:t::History<Key<A,O>,nat>,q:Key<A,O>|{
        let low=t::last_count(h);seq![low+count::min(request(q),(16-low) as nat)]
    }
}
pub open spec fn unit<A,O>()->t::Capacity<Key<A,O>,nat> {
    |_:t::History<Key<A,O>,nat>|1nat
}
proof fn full_reads<A,O>(h:t::History<Key<A,O>,nat>,v:t::History<Key<A,O>,nat>,used:nat)
    requires facts(v,t::last_count(h)),t::last_count(h)<=used,
        t::last_count(h)==16 || tight_cut(v,used),
    ensures t::matches(h,v,full_menu(),unit(),0),
    decreases v.len(),
{
    if v.len()>0 {
        let low=t::last_count(h);let (q,next)=v.first();let after=used+count::min(request(q),16);
        if low<16 {
            no_slack(v,low,used);
            if q.1.2!=Some(true) {no_slack(v.drop_first(),next,after);}
        }
        let rows=full_menu()(h,q);
        assert(rows =~= seq![next]);
        assert(rows.take(0) =~= Seq::<nat>::empty());
        t::locate(h,q,rows,unit(),0,0);
        let more=h.push((q,next));
        assert(t::last_count(more)==next);
        full_reads(more,v.drop_first(),after);
    }
}

pub proof fn tight_application<M,A,T,O,F,N,V,K,D,L>(weights:Seq<f32>,plan:risk::ClockPlan<M,A,T,O>,
    effect:risk::Effect<M,A,bool,T>,encode:count::Packet<bool>,done:core::Finish<bool>,addr:j::Address,
    p:j::Propose<N,A,V,D>,fun:j::Functionality<F,st::Request,A,D,K,L>,b:j::Publish<N,A,D,L,V,Residual<O>>,
    env:j::Env<Row<O>,st::Request>,host:j::Host<Row<O>,A>,s:risk::Left<M>,fs:F,ms:N,
    lc:Seq<(bool,T)>,rc:Seq<(K,V)>)
    requires accounted(s,0),
        tight_cut(game::path(world(app::actual(weights,plan,effect,encode,done,addr)),env,host,s,seq![],0,lc),0),
        game::residual(world(app::actual(weights,plan,effect,encode,done,addr)),j::ideal(p,fun,b),
            env,host,s,(fs,ms),seq![],lc,rc),
    ensures ({
        let w=world(app::actual(weights,plan,effect,encode,done,addr));
        j::run(w,env,host,s,seq![],lc)==j::run(j::ideal(game::propose(p),fun,
            game::publish(b,full_menu(),unit())),env,host,(fs,(ms,seq![],0nat)),seq![],rc)
    }),
{
    let w=world(app::actual(weights,plan,effect,encode,done,addr));
    cutoff_counts(weights,plan,effect,encode,done,addr,env,host,s,seq![],0,lc);
    full_reads(seq![],game::path(w,env,host,s,seq![],0,lc),0);
    game::replay(w,p,fun,b,env,host,s,fs,ms,seq![],seq![],0,full_menu(),unit(),lc,rc);
}

// Even with a fixed request and one available byte, the buffer admits a
// single positive return at any chosen index or after the entire window.
pub proof fn crossing_step(index:nat,when:nat)
    ensures ({
        let before=if index<=when {1nat} else {0nat};
        let grant=if index==when {1nat} else {0nat};
        count::count(count::State::Body(before),count::Io::Read{request:1,grant})==
            (count::State::Body(if index<when {1nat} else {0nat}),Some((1nat,grant)))
    }),
{}

pub proof fn blind_read_limit(predictions:Seq<(Seq<nat>,nat)>,opportunities:nat)
    ensures exists|when:nat| when<=opportunities &&
        (#[trigger] t::hits(predictions,t::crossing(when,opportunities)))*(opportunities+1)<=t::mass(predictions),
{t::blind_limit(predictions,opportunities);}

}
