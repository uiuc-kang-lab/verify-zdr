//! Finite adaptive real/ideal coupling and reached monitored-event bounds.
use vstd::prelude::*;
use crate::{composition::Transport,effects::Hash,receipt_attempts::{self,Attempt,Events},
    receipt_demand,receipt_schedule::{self as sim,Public},transcript::{self,History,Lane,Poll,Schedule,Streams}};

verus! {
pub type Source<T> = spec_fn(History,Lane)->Attempt<T>;
pub open spec fn actual<T:Transport>(source:Source<T>,h:History,lane:Lane)->Attempt<T> {
    source(receipt_attempts::origin(h,lane),lane)
}
pub open spec fn real_stream<T:Transport>(source:Source<T>)->Streams {
    |h:History,lane:Lane| actual(source,h,lane).writes()
}
pub open spec fn missing<T:Transport>(a:Attempt<T>,p:Public,h:History,poll:Poll)->bool {
    let x=a.input();let y=sim::snapshot(p,h,poll.lane);
    let dx=sim::load(x,h,poll);let dy=sim::load(y,h,poll);
    x.leak!=y.leak || dx!=dy || (dx.hashes() && x.received!=y.received)
}
pub proof fn matched_poll<T:Transport,D:Hash>(source:Source<T>,p:Public,h:History,poll:Poll,digest:spec_fn(Seq<u8>)->[u8;32])
    requires actual(source,h,poll.lane).valid::<D>(digest),!missing(actual(source,h,poll.lane),p,h,poll),
    ensures transcript::next(h,poll,real_stream(source)(h,poll.lane))==transcript::next(h,poll,sim::reference::<D>(p)(h,poll.lane)),
{
    let a=actual(source,h,poll.lane);let x=a.input();let y=sim::snapshot(p,h,poll.lane);
    let d=sim::load(x,h,poll);
    receipt_attempts::source_input::<T,D>(a,digest);
    receipt_demand::poll_bytes::<D>(x,h,poll);receipt_demand::poll_bytes::<D>(y,h,poll);
    if !d.hashes() {
        assert(d.lo==0 && d.hi==0);
        receipt_demand::digest_free(d,D::digest(x.received),D::digest(y.received));
    }
}
pub open spec fn admissible<T:Transport,D:Hash>(source:Source<T>,sched:Schedule,h:History,
    fuel:nat,digest:spec_fn(Seq<u8>)->[u8;32])->bool decreases fuel {
    if fuel==0 {true} else {match sched(h) {None=>true,Some(poll)=>{
        let a=actual(source,h,poll.lane);
        a.valid::<D>(digest) && admissible::<T,D>(source,sched,
            h.push(transcript::next(h,poll,a.writes())),(fuel-1) as nat,digest)
    }}}
}

pub struct Counts {
    pub attempts:Set<Lane>,pub receipts:Set<Lane>,pub unauthorized:Set<Lane>,pub packets:Set<Lane>,
    pub unissued:Set<Lane>,pub collisions:Set<Lane>,pub reused:Set<Lane>,pub polls:nat,
}
impl Counts {
    pub open spec fn zero()->Counts { Counts {attempts:Set::empty(),receipts:Set::empty(),unauthorized:Set::empty(),
        packets:Set::empty(),unissued:Set::empty(),collisions:Set::empty(),reused:Set::empty(),polls:0} }
    pub open spec fn add(self,lane:Lane,e:Events,packet:bool)->Counts {
        Counts {attempts:self.attempts.insert(lane),receipts:sim::add(self.receipts,e.receipt,lane),
            unauthorized:sim::add(self.unauthorized,e.receipt && !e.owner,lane),
            packets:sim::add(self.packets,packet,lane),unissued:sim::add(self.unissued,e.receipt && e.unissued,lane),
            collisions:sim::add(self.collisions,e.receipt && e.collision,lane),reused:sim::add(self.reused,e.receipt && e.reuse,lane),
            polls:self.polls+1}
    }
    pub open spec fn charge(self)->nat {self.packets.len()+self.unissued.len()+self.collisions.len()+self.reused.len()}
}
/// A repeated poll adds a scheduling step; its existing lane's packet and
/// monitored events retain exactly one charge in each applicable category.
pub proof fn repeat_poll(c:Counts,l:Lane,e:Events,packet:bool)
    ensures ({let once=c.add(l,e,packet);let twice=once.add(l,e,packet);
        twice.polls==once.polls+1 && twice.attempts==once.attempts && twice.receipts==once.receipts
        && twice.unauthorized==once.unauthorized && twice.packets==once.packets
        && twice.unissued==once.unissued && twice.collisions==once.collisions && twice.reused==once.reused}),
{
    let once=c.add(l,e,packet);let twice=once.add(l,e,packet);
    assert(twice.attempts =~= once.attempts);assert(twice.receipts =~= once.receipts);
    assert(twice.unauthorized =~= once.unauthorized);assert(twice.packets =~= once.packets);
    assert(twice.unissued =~= once.unissued);assert(twice.collisions =~= once.collisions);assert(twice.reused =~= once.reused);
}
pub struct Inspection {pub history:History,pub count:Counts}
pub open spec fn inspect<T:Transport>(source:Source<T>,p:Public,sched:Schedule,h:History,fuel:nat,
    digest:spec_fn(Seq<u8>)->[u8;32])->Inspection decreases fuel {
    if fuel==0 {Inspection {history:h,count:Counts::zero()}} else {match sched(h) {
        None=>Inspection {history:h,count:Counts::zero()},
        Some(poll)=>{
            let lane=poll.lane;let a=actual(source,h,lane);let next=transcript::next(h,poll,a.writes());
            let rest=inspect(source,p,sched,h.push(next),(fuel-1) as nat,digest);
            Inspection {history:rest.history,count:rest.count.add(lane,a.events(digest),missing(a,p,h,poll))}
        }
    }}
}
pub proof fn path<T:Transport,D:Hash>(source:Source<T>,p:Public,sched:Schedule,h:History,fuel:nat,
    digest:spec_fn(Seq<u8>)->[u8;32])
    requires admissible::<T,D>(source,sched,h,fuel,digest),
    ensures ({
        let v=inspect(source,p,sched,h,fuel,digest);let c=v.count;
        &&& v.history==transcript::run(real_stream(source),sched,h,fuel) && v.history.len()==h.len()+c.polls
        &&& c.receipts.subset_of(c.attempts) && c.attempts.len()<=c.polls<=fuel && c.packets.subset_of(c.attempts)
        &&& c.unauthorized.subset_of(c.receipts) && c.unissued.subset_of(c.receipts)
        &&& c.collisions.subset_of(c.receipts) && c.reused.subset_of(c.receipts)
        &&& forall|l:Lane| #[trigger] c.unauthorized.contains(l) ==> c.unissued.contains(l)||c.collisions.contains(l)||c.reused.contains(l)
        &&& c.packets.len()==0 ==> v.history==transcript::run(sim::reference::<D>(p),sched,h,fuel)
    }),
    decreases fuel,
{
    if fuel>0 {if let Some(poll)=sched(h) {
        let l=poll.lane;let a=actual(source,h,l);let next=transcript::next(h,poll,a.writes());
        let rest=inspect(source,p,sched,h.push(next),(fuel-1) as nat,digest);
        path::<T,D>(source,p,sched,h.push(next),(fuel-1) as nat,digest);
        let e=a.events(digest);let b=missing(a,p,h,poll);let c=rest.count.add(l,e,b);
        assert forall|k:Lane| #[trigger] c.unauthorized.contains(k) implies c.unissued.contains(k)||c.collisions.contains(k)||c.reused.contains(k) by {
            if k==l && e.receipt && !e.owner {assert(e.unissued || e.collision || e.reuse);}
        }
        if c.packets.len()==0 {
            assert(c.packets =~= Set::empty());
            assert(!b);matched_poll::<T,D>(source,p,h,poll,digest);
        }
    }}
}

pub struct Tape<T:Transport,A> {pub source:Source<T>,pub public:Public,pub aux:A,pub weight:nat}
pub struct Totals {
    pub mass:nat,pub real_wins:nat,pub ideal_wins:nat,pub exceptional:nat,
    pub packet_mass:nat,pub issue_mass:nat,pub collision_mass:nat,pub reuse_mass:nat,
    pub polls:nat,pub attempts:nat,pub receipts:nat,pub digest_calls:nat,pub digest_lanes:nat,pub digest_polls:nat,pub announcements:nat,
}
impl Totals {
    pub open spec fn zero()->Totals {Totals {mass:0,real_wins:0,ideal_wins:0,exceptional:0,
        packet_mass:0,issue_mass:0,collision_mass:0,reuse_mass:0,polls:0,attempts:0,receipts:0,
        digest_calls:0,digest_lanes:0,digest_polls:0,announcements:0}}
    pub open spec fn loss(self)->nat {self.packet_mass+self.issue_mass+self.collision_mass+self.reuse_mass}
}
pub open spec fn score<T:Transport,D:Hash,A>(tapes:Seq<Tape<T,A>>,sched:spec_fn(A)->Schedule,
    observe:spec_fn(A,History)->bool,fuel:nat,digest:spec_fn(Seq<u8>)->[u8;32])->Totals decreases tapes.len() {
    if tapes.len()==0 {Totals::zero()} else {
        let prev=score::<T,D,A>(tapes.drop_last(),sched,observe,fuel,digest);let t=tapes.last();let w=t.weight;
        let schedule=sched(t.aux);
        let v=inspect(t.source,t.public,schedule,Seq::empty(),fuel,digest);let c=v.count;
        let model=sim::run::<D>(t.public,schedule,sim::empty(),fuel);let u=sim::used(t.public,model.view);
        Totals {mass:prev.mass+w,real_wins:prev.real_wins+if observe(t.aux,v.history){w}else{0nat},
            ideal_wins:prev.ideal_wins+if observe(t.aux,model.view){w}else{0nat},
            exceptional:prev.exceptional+if v.history!=model.view || c.unauthorized.len()>0 {w}else{0nat},
            packet_mass:prev.packet_mass+w*c.packets.len(),issue_mass:prev.issue_mass+w*c.unissued.len(),
            collision_mass:prev.collision_mass+w*c.collisions.len(),reuse_mass:prev.reuse_mass+w*c.reused.len(),
            polls:prev.polls+w*c.polls,attempts:prev.attempts+w*c.attempts.len(),receipts:prev.receipts+w*c.receipts.len(),
            digest_calls:prev.digest_calls+w*model.calls,digest_lanes:prev.digest_lanes+w*model.lookups,digest_polls:prev.digest_polls+w*u.hits,
            announcements:prev.announcements+w*model.announcements}
    }
}

proof fn weighted(w:nat,a:nat,b:nat)
    requires a<=b,
    ensures w*a<=w*b,
{
    vstd::arithmetic::mul::lemma_mul_inequality(a as int,b as int,w as int);
    vstd::arithmetic::mul::lemma_mul_is_commutative(a as int,w as int);
    vstd::arithmetic::mul::lemma_mul_is_commutative(b as int,w as int);
}

/// Both experiments run their own adaptive scheduler against their own history.
/// Only visited lanes on the source trajectory enter the exception charges.
pub proof fn reduction<T:Transport,D:Hash,A>(tapes:Seq<Tape<T,A>>,sched:spec_fn(A)->Schedule,
    observe:spec_fn(A,History)->bool,fuel:nat,digest:spec_fn(Seq<u8>)->[u8;32])
    requires forall|i:int| 0<=i<tapes.len() ==> #[trigger] admissible::<T,D>(
        tapes[i].source,sched(tapes[i].aux),Seq::empty(),fuel,digest),
    ensures ({
        let x=score::<T,D,A>(tapes,sched,observe,fuel,digest);
        &&& x.real_wins<=x.ideal_wins+x.exceptional && x.ideal_wins<=x.real_wins+x.exceptional
        &&& x.exceptional<=x.mass && x.exceptional<=x.loss()
        &&& x.receipts<=x.attempts<=x.polls<=fuel*x.mass
        &&& x.digest_calls<=x.digest_lanes<=x.digest_polls<=fuel*x.mass
        &&& x.digest_lanes<=x.announcements<=fuel*x.mass
    }),
    decreases tapes.len(),
{
    if tapes.len()>0 {
        let prior=tapes.drop_last();let t=tapes.last();let w=t.weight;let schedule=sched(t.aux);
        assert forall|i:int| 0<=i<prior.len() implies #[trigger] admissible::<T,D>(prior[i].source,sched(prior[i].aux),Seq::empty(),fuel,digest) by {
            assert(prior[i]==tapes[i]);
        }
        reduction::<T,D,A>(prior,sched,observe,fuel,digest);
        path::<T,D>(t.source,t.public,schedule,Seq::empty(),fuel,digest);
        sim::cached_budget::<D>(t.public,schedule,fuel);
        let v=inspect(t.source,t.public,schedule,Seq::empty(),fuel,digest);let c=v.count;
        let model=sim::run::<D>(t.public,schedule,sim::empty(),fuel);let u=sim::used(t.public,model.view);
        ideal_polls::<D>(t.public,schedule,Seq::empty(),fuel);
        if c.unauthorized.len()>0 {
            let l=c.unauthorized.choose();
            assert(c.unauthorized.contains(l));
            assert(c.unissued.contains(l)||c.collisions.contains(l)||c.reused.contains(l));
        }
        if v.history!=model.view || c.unauthorized.len()>0 {weighted(w,1,c.charge());}
        vstd::set_lib::lemma_len_subset(c.receipts,c.attempts);
        weighted(w,c.receipts.len(),c.attempts.len());weighted(w,c.attempts.len(),c.polls);weighted(w,c.polls,fuel);
        weighted(w,model.lookups,model.announcements);weighted(w,model.announcements,fuel);
        weighted(w,model.calls,u.lanes.len());weighted(w,u.lanes.len(),u.hits);weighted(w,u.hits,fuel);
        let prev=score::<T,D,A>(prior,sched,observe,fuel,digest);
        assert(w*c.charge()==w*c.packets.len()+w*c.unissued.len()+w*c.collisions.len()+w*c.reused.len()) by(nonlinear_arith);
        assert(fuel*(prev.mass+w)==fuel*prev.mass+w*fuel) by(nonlinear_arith);
    }
}
proof fn ideal_polls<D:Hash>(p:Public,sched:Schedule,h:History,fuel:nat)
    ensures transcript::run(sim::reference::<D>(p),sched,h,fuel).len()<=h.len()+fuel,
    decreases fuel,
{
    if fuel>0 {if let Some(poll)=sched(h) {
        ideal_polls::<D>(p,sched,h.push(transcript::next(h,poll,sim::reference::<D>(p)(h,poll.lane))),(fuel-1) as nat);
    }}
}
}
