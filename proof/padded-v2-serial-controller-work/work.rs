//! Accumulate the actual serial proposal and public journal work at reached cuts.
use crate::{causal_request as request, common, dynamic_emission as send, emission, ordinary,
    prompt_gate as gate, prompt_history as history, controller as prompt, public_history as public,
    serial_controller as controller, serial_dispatch as dispatch};
use confined_boundary::{effects::Hash, noise_nk::Primitives};
use vstd::prelude::*;

verus! {

#[derive(Copy,Clone)]
pub struct Counts {
    pub cuts:usize,
    pub notices:usize,
    pub requests:usize,
    pub responses:usize,
    pub appended:usize,
    pub own:usize,
    pub attempts:usize,
}

#[derive(Copy,Clone)]
pub struct CutWork {
    pub request:bool,
    pub response:bool,
    pub appended:bool,
    pub own:bool,
    pub attempt:bool,
}

pub open spec fn bit(b:bool) -> nat { if b {1} else {0} }

pub open spec fn well(w:Counts) -> bool {
    &&& (w.requests as nat)+(w.responses as nat)<=w.cuts
    &&& w.appended<=w.cuts
    &&& w.attempts<=w.own<=w.cuts
}

pub open spec fn add_cut(w:Counts,a:CutWork,n:Counts) -> bool {
    &&& n.cuts==w.cuts+1 && n.notices==w.notices
    &&& n.requests==w.requests+bit(a.request) && n.responses==w.responses+bit(a.response)
    &&& n.appended==w.appended+bit(a.appended) && n.own==w.own+bit(a.own)
    &&& n.attempts==w.attempts+bit(a.attempt)
}

pub open spec fn add_notice(w:Counts,n:Counts) -> bool {
    n==Counts { notices:(w.notices+1) as usize,..w }
}

impl Counts {
    fn empty() -> (n:Self)
        ensures n==(Counts { cuts:0,notices:0,requests:0,responses:0,appended:0,own:0,attempts:0 }),
    {
        Counts { cuts:0,notices:0,requests:0,responses:0,appended:0,own:0,attempts:0 }
    }

    fn record_cut(&mut self,a:CutWork)
        requires well(*old(self)), old(self).cuts<usize::MAX,
            !(a.request && a.response), a.attempt ==> a.own,
        ensures well(*final(self)), add_cut(*old(self),a,*final(self)),
    {
        self.cuts+=1;
        if a.request { self.requests+=1; }
        if a.response { self.responses+=1; }
        if a.appended { self.appended+=1; }
        if a.own { self.own+=1; }
        if a.attempt { self.attempts+=1; }
    }

    fn record_notice(&mut self)
        requires well(*old(self)), old(self).notices<usize::MAX,
        ensures well(*final(self)), add_notice(*old(self),*final(self)),
    {
        self.notices+=1;
    }
}

pub open spec fn add_raw(prior:request::Journal,before:crate::raw_history::Full,after:crate::raw_history::Full)
    -> request::Journal {
    if before==after { prior }
    else { prior.push(history::Row::Seen(history::Public::Original(public::row(after.last())))) }
}

pub open spec fn append_notice(prior:request::Journal,n:gate::Notice) -> request::Journal {
    prior.push(history::Row::Seen(history::Public::Prompt(n)))
}

proof fn raw_reconcile(
    slots:Seq<gate::Gate>, prior:request::Journal, before:crate::raw_history::Full, after:crate::raw_history::Full,
)
    requires slots==history::lookup(1,prior), slots.len()==1,
        request::projected(prior)==public::project(before), public::one_row(before,after),
    ensures request::projected(add_raw(prior,before,after))==public::project(after),
        history::lookup(1,add_raw(prior,before,after))==slots,
{
    if before!=after {
        let observed=history::Row::Seen(history::Public::Original(public::row(after.last())));
        assert(prior.push(observed).drop_last() =~= prior);
        prompt::append_one(prior,slots,observed);
        public::append_projection(before,after.last());
        assert(history::public(prior.push(observed)) =~= history::public(prior).push(
            history::Public::Original(public::row(after.last()))));
        assert(history::public(prior.push(observed)).drop_last() =~= history::public(prior));
    }
}

proof fn selection_raw(prior:request::Journal,cut:controller::Cut)
    ensures request::projected(controller::prior_after(prior,cut))==request::projected(prior),
{
    if let controller::Cut::Routed(controller::Route::Request(i))=cut {
        assert(prior.push(history::Row::OwnSelect(i)).drop_last() =~= prior);
    }
}

proof fn notice_raw(prior:request::Journal,n:gate::Notice)
    ensures request::projected(append_notice(prior,n))==request::projected(prior),
{
    let next=append_notice(prior,n);
    assert(next.drop_last() =~= prior);
    assert(history::public(next).drop_last() =~= history::public(prior));
}

pub fn flags(out:&dispatch::Decision, request:bool, response:bool, appended:bool) -> (a:CutWork)
    ensures a.request==request, a.response==response, a.appended==appended,
        a.own==dispatch::move_of(*out).is_some(),
        a.attempt==(dispatch::move_of(*out).is_some() && send::arm(dispatch::move_of(*out).unwrap()).is_some()),
        a.attempt ==> a.own,
{
    let own=match out { dispatch::Decision::None => false, _ => true };
    let attempt=match out { dispatch::Decision::Send { enabled:true,.. } => true, _ => false };
    CutWork { request,response,appended,own,attempt }
}

pub struct Metered<'a,T:public::ApplicationRow> {
    seat:controller::Seat,
    cache:public::Cache<'a,T>,
    work:Counts,
}

impl<'a,T:public::ApplicationRow> Metered<'a,T> {
    pub closed spec fn counts(&self) -> Counts { self.work }
    pub closed spec fn projection(&self) -> crate::raw_driver::Public { self.cache.model() }
    pub closed spec fn slots(&self) -> Seq<gate::Gate> { self.seat.slots() }
    pub closed spec fn own_cache(&self) -> dispatch::Slot { self.seat.own_cache() }
    pub closed spec fn seat_matches<G>(&self,fixed:controller::Installed<G>,prior:request::Journal,own:Seq<send::Move>)
        -> bool {
        self.seat.well_formed(fixed,prior,own)
    }

    pub open spec fn at<G>(&self,fixed:controller::Installed<G>,prior:request::Journal,state:common::State<G>) -> bool {
        &&& self.seat_matches(fixed,prior,state.own)
        &&& self.projection()==public::project(state.app.history)
        &&& self.projection()==request::projected(prior)
        &&& well(self.counts())
    }

    pub fn start<G>(word:u64,limit:Option<u64>,Ghost(fixed):Ghost<controller::Installed<G>>,
        Ghost(source):Ghost<common::State<G>>) -> (out:Self)
        requires fixed.word==word, fixed.limit==limit, source.app.history.len()==0, source.own.len()==0,
        ensures out.at(fixed,seq![],source), out.counts().cuts==0, out.counts().notices==0,
    {
        let seat=controller::Seat::start(word,limit);
        let cache=public::Cache::empty();
        let work=Counts::empty();
        proof {
            assert(source.app.history =~= Seq::empty());
            assert(source.own =~= Seq::empty());
            assert(public::project(source.app.history) =~= Seq::empty());
        }
        Metered { seat,cache,work }
    }

    pub fn measured(&self) -> (w:Counts)
        ensures w==self.counts(),
    {
        self.work
    }

    pub fn view(&self) -> (view:&[public::Row<'a,T>])
        ensures public::modeled(view@)==self.projection(),
    {
        self.cache.view()
    }

    pub fn observe_notice<G>(&mut self,n:gate::Notice, Ghost(fixed):Ghost<controller::Installed<G>>,
        Ghost(prior):Ghost<request::Journal>,Ghost(s):Ghost<common::State<G>>)
        requires old(self).at(fixed,prior,s), old(self).counts().notices<usize::MAX,
        ensures final(self).at(fixed,append_notice(prior,n),s),
            add_notice(old(self).counts(),final(self).counts()),
            step_link(Prefix {state:s,prior,counts:old(self).counts()},
                Prefix {state:s,prior:append_notice(prior,n),counts:final(self).counts()}),
    {
        let notice=history::Row::Seen(history::Public::Prompt(n));
        self.seat.observe(&notice,Ghost(prior));
        self.work.record_notice();
        proof { notice_raw(prior,n); }
    }

    pub fn step<D:Hash,P:Primitives,G>(
        &mut self, cut:controller::Cut<'a>, observation:Option<public::Row<'a,T>>,
        Ghost(fixed):Ghost<controller::Installed<G>>, Ghost(prior):Ghost<request::Journal>,
        Ghost(s):Ghost<common::State<G>>, Ghost(p):Ghost<common::Source<P,G>>,
        Ghost(epochs):Ghost<emission::Epochs>,
    ) -> (result:(dispatch::Decision<'a>,CutWork))
        requires ({
            let n=common::step::<_,D,_,_>(controller::lower(fixed,prior),fixed.word,epochs,p,s);
            &&& old(self).at(fixed,prior,s)
            &&& old(self).counts().cuts<usize::MAX
            &&& ordinary::choice(p,s.app).is_some()
            &&& controller::typed_route(fixed,request::projected(prior),s.own,ordinary::choice(p,s.app),cut)
            &&& dispatch::recordable(old(self).own_cache(),dispatch::decision(old(self).own_cache(),
                controller::propose(old(self).slots(),fixed.word,fixed.limit,cut)))
            &&& observation.is_some()==(s.app.history!=n.app.history)
            &&& observation matches Some(r) ==> r.model()==public::row(n.app.history.last())
        }),
        ensures ({
            let program=controller::lower(fixed,prior);
            let n=common::step::<_,D,_,_>(program,fixed.word,epochs,p,s);
            let journal=add_raw(controller::prior_after(prior,cut),s.app.history,n.app.history);
            let (out,a)=result;
            &&& final(self).at(fixed,journal,n)
            &&& dispatch::move_of(out)==dispatch::original_move(program,fixed.word,
                request::projected(prior),s.own,ordinary::choice(p,s.app))
            &&& a.request==(cut matches controller::Cut::Routed(controller::Route::Request(_)))
            &&& a.response==(cut matches controller::Cut::Routed(controller::Route::Response(_)))
            &&& n.app.history.len()==s.app.history.len()+bit(a.appended)
            &&& n.own.len()==s.own.len()+bit(a.own)
            &&& n.attempts.len()==s.attempts.len()+bit(a.attempt)
            &&& add_cut(old(self).counts(),a,final(self).counts())
            &&& step_link(Prefix {state:s,prior,counts:old(self).counts()},
                Prefix {state:n,prior:journal,counts:final(self).counts()})
        }),
    {
        hide(common::step);
        hide(controller::lower);
        let ghost original_cut=cut;
        let ghost initial_count=self.counts();
        let request=match &cut { controller::Cut::Routed(controller::Route::Request(_)) => true, _ => false };
        let response=match &cut { controller::Cut::Routed(controller::Route::Response(_)) => true, _ => false };
        let ghost program=controller::lower(fixed,prior);
        let ghost n=common::step::<_,D,_,_>(program,fixed.word,epochs,p,s);
        let out=self.seat.step::<D,P,G>(cut,Ghost(fixed),Ghost(prior),Ghost(s),Ghost(p),Ghost(epochs));
        let appended=public::sync_step::<T,u64,P,D,G>(&mut self.cache,observation,Ghost(program),
            Ghost(fixed.word),Ghost(epochs),Ghost(p),Ghost(s));
        let charge=flags(&out,request,response,appended);
        proof {
            public::transition::<_,_,D,_>(program,fixed.word,epochs,p,s);
            selection_raw(prior,original_cut);
            let selected=controller::prior_after(prior,original_cut);
            raw_reconcile(self.seat.slots(),selected,s.app.history,n.app.history);
            assert(selected.len()==prior.len()+bit(request));
            assert(add_raw(selected,s.app.history,n.app.history).len()==selected.len()+bit(appended));
        }
        self.work.record_cut(charge);
        proof {
            let a=Prefix {state:s,prior,counts:initial_count};
            let b=Prefix {state:n,prior:add_raw(controller::prior_after(prior,original_cut),s.app.history,n.app.history),
                counts:self.counts()};
            link_cut(a,b,charge);
        }
        (out,charge)
    }
}

pub struct Prefix<G> {
    pub state:common::State<G>,
    pub prior:request::Journal,
    pub counts:Counts,
}

pub open spec fn step_link<G>(a:Prefix<G>,b:Prefix<G>) -> bool {
    ||| b.state==a.state && add_notice(a.counts,b.counts) && a.counts.notices<usize::MAX
        && b.prior.len()==a.prior.len()+1
    ||| exists|w:CutWork| #[trigger] add_cut(a.counts,w,b.counts)
        && b.prior.len()==a.prior.len()+bit(w.request)+bit(w.appended)
        && b.state.app.history.len()==a.state.app.history.len()+bit(w.appended)
        && b.state.own.len()==a.state.own.len()+bit(w.own)
        && b.state.attempts.len()==a.state.attempts.len()+bit(w.attempt)
}

proof fn link_cut<G>(a:Prefix<G>,b:Prefix<G>,w:CutWork)
    requires add_cut(a.counts,w,b.counts),
        b.prior.len()==a.prior.len()+bit(w.request)+bit(w.appended),
        b.state.app.history.len()==a.state.app.history.len()+bit(w.appended),
        b.state.own.len()==a.state.own.len()+bit(w.own),
        b.state.attempts.len()==a.state.attempts.len()+bit(w.attempt),
    ensures step_link(a,b),
{
    assert(exists|x:CutWork| x==w && #[trigger] add_cut(a.counts,x,b.counts)
        && b.prior.len()==a.prior.len()+bit(x.request)+bit(x.appended)
        && b.state.app.history.len()==a.state.app.history.len()+bit(x.appended)
        && b.state.own.len()==a.state.own.len()+bit(x.own)
        && b.state.attempts.len()==a.state.attempts.len()+bit(x.attempt));
}

pub proof fn original_prefix_cost<G>(trace:Seq<Prefix<G>>)
    requires trace.len()>0,
        forall|i:int| 0<=i && i+1<trace.len() ==> #[trigger] step_link(trace[i],trace[i+1]),
    ensures ({
        let a=trace.first(); let b=trace.last();
        &&& b.state.app.history.len()+a.counts.appended==a.state.app.history.len()+b.counts.appended
        &&& b.state.own.len()+a.counts.own==a.state.own.len()+b.counts.own
        &&& b.state.attempts.len()+a.counts.attempts==a.state.attempts.len()+b.counts.attempts
        &&& b.prior.len()+a.counts.requests+a.counts.appended+a.counts.notices
            ==a.prior.len()+b.counts.requests+b.counts.appended+b.counts.notices
        &&& (b.counts.cuts as nat)+(b.counts.notices as nat)+1
            ==(a.counts.cuts as nat)+(a.counts.notices as nat)+trace.len()
    }),
    decreases trace.len(),
{
    if trace.len()>1 {
        let before=trace.drop_last();
        let k=trace.len() as int-2;
        assert(0<=k && k+1<trace.len());
        let a=trace[k];
        let b=trace.last();
        assert(before.len()>0);
        assert(before.first()==trace.first() && before.last()==a && trace[k+1]==b);
        assert(step_link(trace[k],trace[k+1]));
        assert forall|i:int| 0<=i && i+1<before.len() implies #[trigger] step_link(before[i],before[i+1]) by {
            assert(before[i]==trace[i] && before[i+1]==trace[i+1]);
        }
        assert(step_link(a,b));
        original_prefix_cost(before);
    } else {
        assert(trace.first()==trace.last());
    }
}

pub struct UnitPrices {
    pub baseline:nat,
    pub notice:nat,
    pub request:nat,
    pub response:nat,
    pub append:nat,
    pub own:nat,
    pub attempt:nat,
}

pub open spec fn priced(w:Counts,p:UnitPrices) -> nat {
    (w.cuts as nat)*p.baseline+(w.notices as nat)*p.notice+(w.requests as nat)*p.request+(w.responses as nat)*p.response
        +(w.appended as nat)*p.append+(w.own as nat)*p.own+(w.attempts as nat)*p.attempt
}

pub open spec fn maximum(a:nat,b:nat) -> nat { if a>=b {a} else {b} }

pub proof fn uniform_price(w:Counts,p:UnitPrices,fuel:nat)
    requires well(w), w.cuts<=fuel,
    ensures priced(w,p)<=fuel*(p.baseline+maximum(p.request,p.response)+p.append+p.own+p.attempt)
        +w.notices*p.notice,
{
    let m=maximum(p.request,p.response);
    assert(w.requests*p.request+w.responses*p.response<=w.cuts*m) by(nonlinear_arith)
        requires (w.requests as nat)+(w.responses as nat)<=w.cuts, p.request<=m, p.response<=m;
    assert(w.appended*p.append+w.own*p.own+w.attempts*p.attempt<=w.cuts*(p.append+p.own+p.attempt))
        by(nonlinear_arith) requires w.appended<=w.cuts, w.own<=w.cuts, w.attempts<=w.cuts;
    let q=p.baseline+m+p.append+p.own+p.attempt;
    assert(w.cuts*p.baseline+w.cuts*m+w.cuts*(p.append+p.own+p.attempt)<=fuel*q) by(nonlinear_arith)
        requires q==p.baseline+m+p.append+p.own+p.attempt, w.cuts<=fuel;
}

} // verus!
