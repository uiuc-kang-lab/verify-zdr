verus! {

/// This wrapper owns the original board and incrementally observes only its management marks.
pub struct FifoBoard<'a,R> { board:Board<'a,R>, cursor:Cursor }

pub enum Movement<'a,R> { Wait, Work(Job<'a,R>), Reply(usize,Answer<R>) }

impl<'a,R> Movement<'a,R> {
    pub open spec fn choice(&self) -> Choice {
        match self {
            Self::Wait => Choice::Wait,
            Self::Work(job) => Choice::Serve(job.id()),
            Self::Reply(id,_) => Choice::Deliver(*id),
        }
    }
}

spec fn classified<'a,R>(row:Slot<'a,R>,i:int,h:Heads) -> bool {
    if i<h.delivered {row.state is Delivered}
    else if i<h.stored {row.state is Available}
    else if i==h.stored && h.working {row.state is Working}
    else {row.state is Waiting}
}

impl<'a,R> FifoBoard<'a,R> {
    pub closed spec fn board(&self) -> Board<'a,R> {self.board}
    pub closed spec fn heads(&self) -> Heads {self.cursor.state.unwrap()}
    pub closed spec fn seed(&self) -> u64 {self.cursor.seed}

    pub closed spec fn valid(&self) -> bool {
        let b=self.board; let h=self.heads();
        &&& b.valid() && self.cursor.valid() && self.cursor.state.is_some()
        &&& self.cursor.state==fifo_fold(self.seed(),b.trace())
        &&& h.released==b.count()
        &&& b.active()==if h.working {Some(h.stored)} else {None}
        &&& forall|i:int| 0<=i<b.count() ==> classified(#[trigger] b.rows@[i],i,h)
    }

    pub fn new(seed:u64) -> (v:Self)
        ensures v.valid(), v.seed()==seed, v.heads()==Heads::empty(), v.board().runs().len()==0,
    {
        let board=Board::new();
        proof {assert(board.trace() =~= Seq::empty());}
        Self {board,cursor:Cursor::new(seed)}
    }

    pub fn release(&mut self, op:Scheduled<'a>) -> (id:Option<usize>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).seed()==old(self).seed(),
            final(self).board().preserves_selection(&old(self).board()),
            id.is_none() ==> *final(self)==*old(self),
            id matches Some(i) ==> i==old(self).heads().released &&
                final(self).heads().remaining()==old(self).heads().remaining()+3 &&
                final(self).board().surface()==old(self).board().surface().push(Surface::Released(i,owner(op),op)) &&
                final(self).board().trace()==old(self).board().trace().push(Mark::Release(i,owner(op))),
    {
        let who=address(&op);
        let id=self.board.release(op);
        if let Some(i)=id {
            self.cursor.observe(Mark::Release(i,who));
            proof {
                appended(self.seed(),old(self).board.trace(),Mark::Release(i,who));
                let h=old(self).heads();
                h.transition(self.seed(),Mark::Release(i,who));
                assert(i<usize::MAX);
                assert forall|k:int| 0<=k<self.board.count() implies classified(#[trigger] self.board.rows@[k],k,self.heads()) by {
                    if k<i {
                        assert(self.board.rows@.take(i as int)[k]==self.board.rows@[k]);
                        assert(self.board.rows@[k]==old(self).board.rows@[k]);
                    }
                }
            }
        }
        id
    }

    /// Split-phase service. The Board remains available while the owner moves the Job to Worker::execute.
    pub fn advance(&mut self) -> (out:Movement<'a,R>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).seed()==old(self).seed(),
            out.choice()==Fifo::decision(old(self).seed(),old(self).board().trace()),
            final(self).board().runs()==old(self).board().runs(),
            final(self).heads().remaining()==old(self).heads().remaining()-(if out is Wait {0int} else {1int}),
            match out {
                Movement::Wait => *final(self)==*old(self) && (old(self).heads().remaining()==0 || old(self).heads().working),
                Movement::Work(j) => j.id()==old(self).heads().stored && j.op()==old(self).board().input(j.id()) &&
                    j.prefix()==old(self).board().runs() &&
                    final(self).board().active()==Some(j.id()) &&
                    final(self).board().input(j.id())==j.op() &&
                    final(self).board().surface()==old(self).board().surface() &&
                    final(self).board().trace()==old(self).board().trace().push(Mark::Select(j.id())),
                Movement::Reply(i,v) => i==old(self).heads().delivered && v==old(self).board().buffered(i) &&
                    final(self).board().preserves_selection(&old(self).board()) &&
                    final(self).board().trace()==old(self).board().trace().push(Mark::Deliver(i)) &&
                    final(self).board().surface()==old(self).board().surface().push(Surface::Replied(i,owner(old(self).board().input(i)),v)) &&
                    (exists|k:int| 0<=k<final(self).board().runs().len() &&
                        (#[trigger] final(self).board().runs()[k]).id==i && final(self).board().runs()[k].answer==v),
            },
    {
        let ghost h=self.heads();
        match self.cursor.next() {
            Choice::Wait => { proof {h.transition(self.seed(),Mark::Select(0));} Movement::Wait }
            Choice::Serve(i) => {
                assert(classified(self.board.rows@[i as int],i as int,h));
                let job=self.board.choose(i).unwrap();
                self.cursor.observe(Mark::Select(i));
                proof {
                    h.transition(self.seed(),Mark::Select(i));
                    appended(self.seed(),old(self).board.trace(),Mark::Select(i));
                    assert forall|k:int| 0<=k<self.board.count() implies classified(#[trigger] self.board.rows@[k],k,self.heads()) by {
                        if k!=i {assert(self.board.rows@[k]==old(self).board.rows@[k]);}
                    }
                }
                Movement::Work(job)
            }
            Choice::Deliver(i) => {
                assert(classified(self.board.rows@[i as int],i as int,h));
                let ans=self.board.deliver(i).unwrap();
                self.cursor.observe(Mark::Deliver(i));
                proof {
                    h.transition(self.seed(),Mark::Deliver(i));
                    appended(self.seed(),old(self).board.trace(),Mark::Deliver(i));
                    assert forall|k:int| 0<=k<self.board.count() implies classified(#[trigger] self.board.rows@[k],k,self.heads()) by {
                        if k!=i {assert(self.board.rows@[k]==old(self).board.rows@[k]);}
                    }
                }
                Movement::Reply(i,ans)
            }
        }
    }

    /// Only a genuine completed run with this active selection and worker prefix may be stored.
    pub fn finish(&mut self, ready:Ready<'a,R>)
        requires old(self).valid(),old(self).board().belongs(&ready),
        ensures final(self).valid(), final(self).seed()==old(self).seed(),
            final(self).heads().remaining()==old(self).heads().remaining()-1,
            final(self).board().runs()==old(self).board().runs().push(ready.step()),
            final(self).board().buffered(ready.step().id)==ready.step().answer,
            final(self).board().surface()==old(self).board().surface(),
            final(self).board().trace()==old(self).board().trace().push(Mark::Store(ready.step().id)),
    {
        let i=ready.id;
        let ghost h=self.heads();
        self.board.store(ready);
        self.cursor.observe(Mark::Store(i));
        proof {
            h.transition(self.seed(),Mark::Store(i));
            appended(self.seed(),old(self).board.trace(),Mark::Store(i));
            assert forall|k:int| 0<=k<self.board.count() implies classified(#[trigger] self.board.rows@[k],k,self.heads()) by {
                if k!=i {assert(self.board.rows@[k]==old(self).board.rows@[k]);}
            }
        }
    }
}
}

verus! {
impl<'a,R> FifoBoard<'a,R> {
    /// Each closed service turn includes both the actual selection and its actual return.
    pub closed spec fn turns_left(&self) -> int {
        2*self.heads().released-self.heads().stored-self.heads().delivered
    }

    pub fn closed_turn<G:TrafficOracle<Reply=R>,P:PublicProjection,H:Digest>(
        &mut self, worker:&mut Worker<'a,G,P,H>,
    ) -> (out:Turn<R>) where R:SecondReply
        requires old(self).valid(),old(worker).valid(),old(self).board().runs()==old(worker).runs(),
            !old(self).heads().working,
        ensures final(self).valid(),final(worker).valid(),final(self).board().runs()==final(worker).runs(),
            final(self).seed()==old(self).seed(),!final(self).heads().working,
            out.choice()==Fifo::decision(old(self).seed(),old(self).board().trace()),
            final(self).turns_left()>=0,
            (out is Wait) == (old(self).turns_left()==0),
            final(self).turns_left()==old(self).turns_left()-(if out is Wait {0int} else {1int}),
            match out {
                Turn::Wait => *final(self)==*old(self) && *final(worker)==*old(worker),
                Turn::Served(id,yes) => yes && {
                    let r=final(worker).runs().last();
                    &&& r.id==id && r.op==old(self).board().input(id)
                    &&& final(worker).runs()==old(worker).runs().push(r)
                    &&& r.returned_before==old(worker).quota().machine().finished()
                    &&& r.returned_after==final(worker).quota().machine().finished()
                    &&& final(self).board().buffered(id)==r.answer
                    &&& final(self).board().surface()==old(self).board().surface()
                },
                Turn::Delivered(id,v) => v matches Some(a) && *final(worker)==*old(worker) &&
                    a==old(self).board().buffered(id) &&
                    final(self).board().surface()==old(self).board().surface()
                        .push(Surface::Replied(id,owner(old(self).board().input(id)),a)),
            },
    {
        match self.advance() {
            Movement::Wait => Turn::Wait,
            Movement::Work(job) => {
                let i=job.id;
                let ready=worker.execute(job);
                proof {
                    assert(self.board.belongs(&ready));
                    appended(self.seed(),old(self).board.trace(),Mark::Select(i));
                }
                let ghost selected=self.board.trace();
                self.finish(ready);
                proof {appended(self.seed(),selected,Mark::Store(i));}
                Turn::Served(i,true)
            },
            Movement::Reply(i,value) => {
                proof {appended(self.seed(),old(self).board.trace(),Mark::Deliver(i));}
                Turn::Delivered(i,Some(value))
            },
        }
    }
}
}

verus! {
/// The synchronous path keeps one worker and its quota for the entire schedule.
pub struct Streaming<'a,G:TrafficOracle,P:PublicProjection,H:Digest> where G::Reply:SecondReply {
    board:FifoBoard<'a,G::Reply>,worker:Worker<'a,G,P,H>,
}

impl<'a,G:TrafficOracle,P:PublicProjection,H:Digest> Streaming<'a,G,P,H> where G::Reply:SecondReply {
    pub closed spec fn board(&self) -> FifoBoard<'a,G::Reply> {self.board}
    pub closed spec fn worker(&self) -> Worker<'a,G,P,H> {self.worker}
    pub closed spec fn valid(&self) -> bool {
        self.board.valid() && self.worker.valid() && self.board.board().runs()==self.worker.runs() && !self.board.heads().working
    }

    pub fn new(q:Quota<G,P,H>,seed:u64) -> (v:Self)
        requires q.valid(),
        ensures v.valid(),v.worker().quota()==q,v.board().seed()==seed,v.board().turns_left()==0,
    {
        let board=FifoBoard::new(seed);
        let worker=Worker::new(q);
        proof {assert(board.board().runs() =~= worker.runs());}
        Self {board,worker}
    }

    pub fn release(&mut self,op:Scheduled<'a>) -> (id:Option<usize>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).worker()==old(self).worker(),
            final(self).board().seed()==old(self).board().seed(),
            id.is_none() ==> *final(self)==*old(self),
            id matches Some(i) ==> i==old(self).board().heads().released &&
                final(self).board().turns_left()==old(self).board().turns_left()+2 &&
                final(self).board().board().surface()==old(self).board().board().surface().push(Surface::Released(i,owner(op),op)),
    {
        let who=address(&op);
        let id=self.board.release(op);
        proof {if let Some(i)=id {appended(self.board.seed(),old(self).board.board.trace(),Mark::Release(i,who));}}
        id
    }

    pub fn turn(&mut self) -> (out:Turn<G::Reply>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).board().seed()==old(self).board().seed(),
            out.choice()==Fifo::decision(old(self).board().seed(),old(self).board().board().trace()),
            (out is Wait)==(old(self).board().turns_left()==0),
            final(self).board().turns_left()>=0,
            final(self).board().turns_left()==old(self).board().turns_left()-(if out is Wait {0int} else {1int}),
            match out {
                Turn::Wait => *final(self)==*old(self),
                Turn::Served(id,yes) => yes && {
                    let r=final(self).worker().runs().last();
                    &&& final(self).worker().runs()==old(self).worker().runs().push(r)
                    &&& r.id==id && r.op==old(self).board().board().input(id)
                    &&& r.returned_before==old(self).worker().quota().machine().finished()
                    &&& r.returned_after==final(self).worker().quota().machine().finished()
                    &&& final(self).board().board().surface()==old(self).board().board().surface()
                    &&& final(self).board().board().buffered(id)==r.answer
                },
                Turn::Delivered(id,v) => v matches Some(ans) && final(self).worker()==old(self).worker() &&
                    final(self).board().board().surface()==old(self).board().board().surface()
                        .push(Surface::Replied(id,owner(old(self).board().board().input(id)),ans)) &&
                    ans==old(self).board().board().buffered(id),
            },
    { self.board.closed_turn(&mut self.worker) }
}
}
