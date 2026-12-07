verus! {
pub struct ReadyBoard<'a,R> { board:Board<'a,R>, heads:ReadyHeads }

spec fn ready_class<'a,R>(row:Slot<'a,R>,i:int,h:ReadyHeads) -> bool {
    if h.ready(i) {row.state is Available}
    else if i<h.stored {row.state is Delivered}
    else if i==h.stored && h.active {row.state is Working}
    else {row.state is Waiting}
}

impl<'a,R> ReadyBoard<'a,R> {
    pub closed spec fn board(&self) -> Board<'a,R> {self.board}
    pub closed spec fn h(&self) -> ReadyHeads {self.heads}
    pub closed spec fn valid(&self) -> bool {
        let b=self.board; let h=self.h();
        &&& b.valid() && h.valid() && ready_fold(b.trace())==Some(h)
        &&& h.released==b.count()
        &&& b.active()==if h.active {Some(h.stored)} else {None}
        &&& forall|i:int| 0<=i<b.count() ==> {
            let row=#[trigger] b.rows@[i];
            ready_class(row,i,h) && recorded_owner(b.trace(),i as usize)==Some(row.owner)
        }
    }
    pub fn new() -> (out:Self)
        ensures out.valid(),out.h()==ReadyHeads::empty(),out.board().runs().len()==0,
    {
        let board=Board::new();
        proof {assert(board.trace() =~= Seq::empty());}
        Self{board,heads:ReadyHeads{released:0,stored:0,delivered:0,active:false,owed:None}}
    }

    /// Incremental selection looks up only the public owner field of two already-ready rows.
    fn choose_public(&self) -> (c:Choice)
        requires self.valid(),
        ensures c==pick(self.h(),self.board().trace()),
            c matches Choice::Deliver(i) ==> self.h().ready(i as int) && i<self.board().count(),
            (c is Wait)==(self.h().shape()==ReadyAction::Wait),
    {
        proof {self.heads.step_laws(Mark::Select(0));}
        match self.heads.action() {
            ReadyAction::Wait=>Choice::Wait, ReadyAction::Serve(i)=>Choice::Serve(i),
            ReadyAction::Send(i)=>Choice::Deliver(i),
            ReadyAction::Pair(a,b)=>{
                let first=self.board.rows[a].owner;
                let second=self.board.rows[b].owner;
                Choice::Deliver(if prefer_old(first,second) {a} else {b})
            }
        }
    }

    pub fn release(&mut self,op:Scheduled<'a>) -> (id:Option<usize>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).board().preserves_selection(&old(self).board()),
            id.is_none() ==> *final(self)==*old(self),
            id matches Some(i) ==> i==old(self).h().released &&
                final(self).h().rank()==old(self).h().rank()+3 &&
                final(self).board().trace()==old(self).board().trace().push(Mark::Release(i,owner(op))) &&
                final(self).board().surface()==old(self).board().surface().push(Surface::Released(i,owner(op),op)),
    {
        let who=address(&op); let id=self.board.release(op);
        if let Some(i)=id {
            let e=Mark::Release(i,who);
            proof {assert(i<usize::MAX); self.heads.step_laws(e);}
            self.heads=self.heads.follow(e).unwrap();
            proof {
                ready_append(old(self).board.trace(),e);
                assert forall|k:int| 0<=k<self.board.count() implies {
                    let row=#[trigger] self.board.rows@[k];
                    ready_class(row,k,self.h()) && recorded_owner(self.board.trace(),k as usize)==Some(row.owner)
                } by {
                    owner_append(old(self).board.trace(),e,k as usize);
                    if k<i {
                        assert(self.board.rows@.take(i as int)[k]==self.board.rows@[k]);
                        assert(self.board.rows@[k]==old(self).board.rows@[k]);
                    } else {assert(aligned(self.board.rows@[k],i,self.board.trace(),self.board.runs()));}
                }
            }
        }
        id
    }

    /// On a single-row change the parent preserves all peers and the original input for that row.
    proof fn updated(&self,before:&Self,i:usize,e:Mark)
        requires before.valid(), self.board.valid(),before.h().accept(e)==Some(self.h()),
            self.board.trace()==before.board.trace().push(e), !(e is Release),
            self.board.peers(&before.board,i),self.board.input(i)==before.board.input(i),
            i<self.board.count(),ready_class(self.board.rows@[i as int],i as int,self.h()),
            forall|k:int| 0<=k<self.board.count() && k!=i ==>
                ready_class(#[trigger] before.board.rows@[k],k,self.h()),
            self.board.active()==if self.h().active {Some(self.h().stored)} else {None},
        ensures self.valid(),
    {
        before.h().step_laws(e);ready_append(before.board.trace(),e);
        assert forall|k:int| 0<=k<self.board.count() implies {
            let row=#[trigger] self.board.rows@[k];
            ready_class(row,k,self.h()) && recorded_owner(self.board.trace(),k as usize)==Some(row.owner)
        } by {
            owner_append(before.board.trace(),e,k as usize);
            if k==i {
                assert(aligned(self.board.rows@[k],i,self.board.trace(),self.board.runs()));
                assert(aligned(before.board.rows@[k],i,before.board.trace(),before.board.runs()));
                assert(self.board.rows@[k].owner==before.board.rows@[k].owner);
            } else {assert(self.board.rows@[k]==before.board.rows@[k]);}
        }
    }

    pub fn advance(&mut self) -> (out:Movement<'a,R>)
        requires old(self).valid(),
        ensures final(self).valid(),
            out.choice()==ReadyPriority::decision(0,old(self).board().trace()),
            final(self).board().runs()==old(self).board().runs(),
            final(self).h().rank()==old(self).h().rank()-(if out is Wait {0int} else {1int}),
            match out {
                Movement::Wait => *final(self)==*old(self) && (old(self).h().rank()==0 || old(self).h().active),
                Movement::Work(j) => j.id()==old(self).h().stored && j.op()==old(self).board().input(j.id()) &&
                    j.prefix()==old(self).board().runs() && final(self).board().active()==Some(j.id()) &&
                    final(self).board().input(j.id())==j.op() &&
                    final(self).board().surface()==old(self).board().surface() &&
                    final(self).board().trace()==old(self).board().trace().push(Mark::Select(j.id())),
                Movement::Reply(i,v) => old(self).h().ready(i as int) && v==old(self).board().buffered(i) &&
                    final(self).board().preserves_selection(&old(self).board()) &&
                    final(self).board().trace()==old(self).board().trace().push(Mark::Deliver(i)) &&
                    final(self).board().surface()==old(self).board().surface().push(Surface::Replied(i,owner(old(self).board().input(i)),v)) &&
                    (exists|k:int| 0<=k<final(self).board().runs().len() &&
                        (#[trigger] final(self).board().runs()[k]).id==i && final(self).board().runs()[k].answer==v),
            },
    {
        let ghost h=self.h();
        match self.choose_public() {
            Choice::Wait=>{proof {h.step_laws(Mark::Select(0));} Movement::Wait}
            Choice::Serve(i)=>{
                let e=Mark::Select(i);
                assert(ready_class(self.board.rows@[i as int],i as int,h));
                let job=self.board.choose(i).unwrap();
                proof {h.step_laws(e);}
                self.heads=self.heads.follow(e).unwrap();
                proof {
                    assert forall|k:int| 0<=k<self.board.count() && k!=i implies
                        ready_class(#[trigger] old(self).board.rows@[k],k,self.h()) by {}
                    self.updated(old(self),i,e);
                }
                Movement::Work(job)
            }
            Choice::Deliver(i)=>{
                let e=Mark::Deliver(i);
                assert(ready_class(self.board.rows@[i as int],i as int,h));
                let ans=self.board.deliver(i).unwrap();
                proof {h.step_laws(e);}
                self.heads=self.heads.follow(e).unwrap();
                proof {
                    assert forall|k:int| 0<=k<self.board.count() && k!=i implies
                        ready_class(#[trigger] old(self).board.rows@[k],k,self.h()) by {}
                    self.updated(old(self),i,e);
                }
                Movement::Reply(i,ans)
            }
        }
    }

    pub fn finish(&mut self,ready:Ready<'a,R>)
        requires old(self).valid(),old(self).board().belongs(&ready),
        ensures final(self).valid(),final(self).h().rank()==old(self).h().rank()-1,
            final(self).board().runs()==old(self).board().runs().push(ready.step()),
            final(self).board().buffered(ready.step().id)==ready.step().answer,
            final(self).board().surface()==old(self).board().surface(),
            final(self).board().trace()==old(self).board().trace().push(Mark::Store(ready.step().id)),
    {
        let i=ready.id;let e=Mark::Store(i);
        proof {self.h().step_laws(e);}
        self.board.store(ready);
        self.heads=self.heads.follow(e).unwrap();
        proof {
            assert forall|k:int| 0<=k<self.board.count() && k!=i implies
                ready_class(#[trigger] old(self).board.rows@[k],k,self.h()) by {}
            self.updated(old(self),i,e);
        }
    }
}
}

verus! {
impl<'a,R> ReadyBoard<'a,R> {
    pub closed spec fn turns_left(&self)->int {2*self.h().released-self.h().stored-self.h().delivered}

    pub fn closed_turn<G:TrafficOracle<Reply=R>,P:PublicProjection,H:Digest>(
        &mut self,worker:&mut Worker<'a,G,P,H>,
    )->(out:Turn<R>) where R:SecondReply
        requires old(self).valid(),old(worker).valid(),old(self).board().runs()==old(worker).runs(),!old(self).h().active,
        ensures final(self).valid(),final(worker).valid(),final(self).board().runs()==final(worker).runs(),!final(self).h().active,
            out.choice()==ReadyPriority::decision(0,old(self).board().trace()),
            final(self).turns_left()>=0, (out is Wait)==(old(self).turns_left()==0),
            final(self).turns_left()==old(self).turns_left()-(if out is Wait {0int} else {1int}),
            match out {
                Turn::Wait=>*final(self)==*old(self) && *final(worker)==*old(worker),
                Turn::Served(i,yes)=>yes && {
                    let row=final(worker).runs().last();
                    &&& final(worker).runs()==old(worker).runs().push(row)
                    &&& row.id==i && row.op==old(self).board().input(i)
                    &&& row.returned_before==old(worker).quota().machine().finished()
                    &&& row.returned_after==final(worker).quota().machine().finished()
                    &&& final(self).board().buffered(i)==row.answer
                    &&& final(self).board().surface()==old(self).board().surface()
                },
                Turn::Delivered(i,v)=>v matches Some(ans) && *final(worker)==*old(worker) &&
                    final(self).board().surface()==old(self).board().surface().push(Surface::Replied(i,owner(old(self).board().input(i)),ans)) &&
                    ans==old(self).board().buffered(i),
            },
    {
        match self.advance() {
            Movement::Wait=>Turn::Wait,
            Movement::Work(job)=>{
                let i=job.id;let r=worker.execute(job);
                proof {
                    assert(self.board.belongs(&r));
                    ready_append(old(self).board.trace(),Mark::Select(i));
                }
                let ghost prefix=self.board.trace();
                self.finish(r);
                proof {ready_append(prefix,Mark::Store(i));}
                Turn::Served(i,true)
            }
            Movement::Reply(i,v)=>{
                proof {ready_append(old(self).board.trace(),Mark::Deliver(i));}
                Turn::Delivered(i,Some(v))
            }
        }
    }
}

/// On any reachable ready pair, the public-owner comparison selects its first reply.
/// A subsequent admitted release cannot interrupt delivery of the remaining sibling.
pub proof fn ready_pair(h:ReadyHeads,t:Seq<Mark>,a:usize,b:usize,x:Owner,y:Owner,arrival:Mark)
    requires h.valid(),ready_fold(t)==Some(h), h.shape()==ReadyAction::Pair(a,b),
        recorded_owner(t,a)==Some(x),recorded_owner(t,b)==Some(y), arrival is Release,
    ensures ({
        let first=if owner_before(x,y) {a} else {b};
        let second=if owner_before(x,y) {b} else {a};
        let next=t.push(Mark::Deliver(first));
        &&& ReadyPriority::decision(0,t)==Choice::Deliver(first)
        &&& ReadyPriority::decision(0,next)==Choice::Deliver(second)
        &&& (ready_fold(next.push(arrival)).is_some() ==> ReadyPriority::decision(0,next.push(arrival))==Choice::Deliver(second))
    }),
{
    let first=if owner_before(x,y) {a} else {b};
    ready_append(t,Mark::Deliver(first));
    h.step_laws(Mark::Deliver(first));
    ready_append(t.push(Mark::Deliver(first)),arrival);
}

/// An earlier usable answer may be delivered during an outstanding second worker call.
pub proof fn blocked_reply(h:ReadyHeads,t:Seq<Mark>)
    requires h.valid(),ready_fold(t)==Some(h),h.active,h.stored>h.delivered,
    ensures ReadyPriority::decision(0,t)==Choice::Deliver(h.delivered),
        ready_fold(t.push(Mark::Deliver(h.delivered))) matches Some(n) &&
            n.active && n.stored==h.stored && n.released==h.released &&
            ReadyPriority::decision(0,t.push(Mark::Deliver(h.delivered)))==Choice::Wait,
{
    h.step_laws(Mark::Deliver(h.delivered));ready_append(t,Mark::Deliver(h.delivered));
}
}
