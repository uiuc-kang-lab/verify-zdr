verus! {

/// Three monotonically increasing handle boundaries and one in-flight worker bit.
#[derive(Clone,Copy,Debug,PartialEq,Eq)]
pub struct Heads {
    pub released: usize,
    pub stored: usize,
    pub delivered: usize,
    pub working: bool,
}

pub open spec fn window(seed: u64) -> int { 1 + (seed % 2) as int }

impl Heads {
    pub open spec fn empty() -> Self {
        Self { released: 0, stored: 0, delivered: 0, working: false }
    }

    pub open spec fn valid(self, seed: u64) -> bool {
        &&& self.delivered <= self.stored <= self.released
        &&& self.working ==> self.stored < self.released
        &&& self.stored - self.delivered + (if self.working {1int} else {0int}) <= window(seed)
    }

    /// Number of outstanding Select, Store and Deliver marks if releases finish here.
    pub open spec fn remaining(self) -> int {
        3*self.released - 2*self.stored - self.delivered - (if self.working {1int} else {0int})
    }

    pub open spec fn want(self, seed: u64) -> Choice {
        if !self.working && self.stored < self.released && self.stored-self.delivered < window(seed) {
            Choice::Serve(self.stored)
        } else if self.delivered < self.stored {
            Choice::Deliver(self.delivered)
        } else {
            Choice::Wait
        }
    }

    pub fn next(&self, seed: u64) -> (out: Choice)
        requires self.valid(seed),
        ensures out == self.want(seed),
    {
        let width = 1 + (seed % 2) as usize;
        if !self.working && self.stored < self.released && self.stored - self.delivered < width {
            Choice::Serve(self.stored)
        } else if self.delivered < self.stored {
            Choice::Deliver(self.delivered)
        } else {
            Choice::Wait
        }
    }

    pub open spec fn accept(self, seed: u64, event: Mark) -> Option<Self> {
        match event {
            Mark::Release(i, _) if i == self.released && i < usize::MAX =>
                Some(Self {released: (i+1) as usize, ..self}),
            Mark::Select(i) if self.want(seed) == Choice::Serve(i) =>
                Some(Self {working: true, ..self}),
            Mark::Store(i) if self.working && i == self.stored =>
                Some(Self {stored: (i+1) as usize, working: false, ..self}),
            Mark::Deliver(i) if self.want(seed) == Choice::Deliver(i) =>
                Some(Self {delivered: (i+1) as usize, ..self}),
            _ => None,
        }
    }

    pub proof fn transition(self, seed: u64, event: Mark)
        requires self.valid(seed),
        ensures self.accept(seed,event) matches Some(n) ==> n.valid(seed) &&
            n.remaining() == self.remaining() + (if event is Release {3int} else {-1int}),
            self.remaining() >= 0,
            self.want(seed)==Choice::Wait <==> self.delivered==self.stored &&
                (self.working || self.stored==self.released),
            self.remaining()==0 <==> self.released==self.delivered,
    {
        match event {
            Mark::Release(_,_) | Mark::Select(_) | Mark::Store(_) | Mark::Deliver(_) => {}
        }
    }

    fn follow(&self, seed: u64, event: Mark) -> (out: Option<Self>)
        requires self.valid(seed),
        ensures out == self.accept(seed,event),
    {
        match event {
            Mark::Release(i,_) if i==self.released && i<usize::MAX =>
                Some(Self {released:i+1, ..*self}),
            Mark::Select(i) => {
                if let Choice::Serve(j) = self.next(seed) {
                    if i==j { return Some(Self {working:true, ..*self}); }
                }
                None
            }
            Mark::Store(i) if self.working && i==self.stored =>
                Some(Self {stored:i+1, working:false, ..*self}),
            Mark::Deliver(i) => {
                if let Choice::Deliver(j) = self.next(seed) {
                    if i==j { return Some(Self {delivered:i+1, ..*self}); }
                }
                None
            }
            _ => None,
        }
    }
}

pub open spec fn fifo_fold(seed: u64, history: Seq<Mark>) -> Option<Heads>
    decreases history.len(),
{
    if history.len()==0 { Some(Heads::empty()) } else {
        match fifo_fold(seed,history.drop_last()) {
            None => None,
            Some(h) => h.accept(seed,history.last()),
        }
    }
}

pub proof fn appended(seed: u64, prefix: Seq<Mark>, event: Mark)
    ensures fifo_fold(seed,prefix.push(event)) == match fifo_fold(seed,prefix) {
        None => None, Some(h) => h.accept(seed,event),
    },
{
    assert(prefix.push(event).drop_last() =~= prefix);
}

/// This cursor can be retained by either the split-phase board or a public observer.
pub struct Cursor {seed: u64, state: Option<Heads>}

impl Cursor {
    pub closed spec fn value(&self) -> Option<Heads> {self.state}
    pub closed spec fn seed_value(&self) -> u64 {self.seed}

    pub closed spec fn valid(&self) -> bool {
        self.state matches Some(h) ==> h.valid(self.seed)
    }
    pub closed spec fn choice(&self) -> Choice {
        match self.state {None=>Choice::Wait, Some(h)=>h.want(self.seed)}
    }

    pub fn new(seed: u64) -> (out: Self)
        ensures out.valid(), out.seed_value()==seed, out.value()==fifo_fold(seed,Seq::empty()),
    {
        Self {seed, state:Some(Heads {released:0,stored:0,delivered:0,working:false})}
    }

    pub fn observe(&mut self, event: Mark)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).seed_value()==old(self).seed_value(),
            final(self).value()==match old(self).value() {Some(h)=>h.accept(old(self).seed_value(),event),None=>None},
    {
        if let Some(h) = self.state {
            proof { h.transition(self.seed,event); }
            self.state=h.follow(self.seed,event);
        }
    }

    pub fn next(&self) -> (out: Choice)
        requires self.valid(), ensures out==self.choice(),
    {
        match self.state {None=>Choice::Wait, Some(h)=>h.next(self.seed)}
    }

    pub fn admitted(&self) -> (yes: bool)
        ensures yes==self.value().is_some(),
    { self.state.is_some() }

    pub fn replay(seed: u64, marks: &[Mark]) -> (out: Self)
        ensures out.valid(), out.seed_value()==seed, out.value()==fifo_fold(seed,marks@),
    {
        let mut cursor=Self::new(seed);
        let mut i=0;
        while i<marks.len()
            invariant i<=marks.len(), cursor.valid(), cursor.seed==seed,
                cursor.state==fifo_fold(seed,marks@.take(i as int)),
            decreases marks.len()-i,
        {
            cursor.observe(marks[i]);
            proof {
                appended(seed,marks@.take(i as int),marks@[i as int]);
                assert(marks@.take(i as int+1) =~= marks@.take(i as int).push(marks@[i as int]));
            }
            i+=1;
        }
        assert(marks@.take(i as int) =~= marks@);
        cursor
    }
}

pub struct Fifo;
impl Selector for Fifo {
    open spec fn decision(seed: u64, past: Seq<Mark>) -> Choice {
        match fifo_fold(seed,past) {None=>Choice::Wait, Some(h)=>h.want(seed)}
    }
    fn select(seed: u64, past: &[Mark]) -> (out: Choice) {
        Cursor::replay(seed,past).next()
    }
}

/// On the exact public prefix the incremental choice equals the actual Causal::turn choice.
pub fn fifo_turn<'a,G:TrafficOracle,P:PublicProjection,H:Digest>(
    causal: &mut Causal<'a,G,P,H,Fifo>,
) -> (out: Turn<G::Reply>) where G::Reply:SecondReply
    requires old(causal).valid(),
    ensures final(causal).valid(), final(causal).seed()==old(causal).seed(),
        out.choice()==Fifo::decision(old(causal).seed(),old(causal).arbiter().board().trace()),
        match out {
            Turn::Served(id,true) => {
                let b=old(causal).arbiter(); let a=final(causal).arbiter();
                let r=a.worker().runs().last();
                &&& a.worker().runs()==b.worker().runs().push(r)
                &&& r.id==id && r.op==b.board().input(id) && a.board().available(id)
            },
            Turn::Delivered(id,Some(v)) => {
                let a=final(causal).arbiter(); let b=old(causal).arbiter();
                &&& a.worker()==b.worker()
                &&& a.board().surface()==b.board().surface().push(Surface::Replied(id,owner(a.board().input(id)),v))
                &&& exists|k:int| 0<=k<a.worker().runs().len() &&
                    (#[trigger] a.worker().runs()[k]).id==id && a.worker().runs()[k].answer==v
            },
            _ => *final(causal)==*old(causal),
        },
{ causal.turn() }
}
