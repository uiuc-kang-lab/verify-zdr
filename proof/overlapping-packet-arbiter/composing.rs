verus! {
/// One closed service step on the existing worker. A separately moved Job/Ready can use
/// the same public board while the worker is pending, provided the owner routes them back.
pub fn serve<'a,G:TrafficOracle,P:PublicProjection,H:Digest>(
    board:&mut Board<'a,G::Reply>,worker:&mut Worker<'a,G,P,H>,id:usize,
)->(ran:bool) where G::Reply:SecondReply
    requires old(board).valid(),old(worker).valid(),old(board).runs()==old(worker).runs(),
    ensures final(board).valid(),final(worker).valid(),final(board).runs()==final(worker).runs(),
        final(board).surface()==old(board).surface(),final(worker).initial()==old(worker).initial(),
        ran==(old(board).active().is_none() && id<old(board).count() && old(board).waiting(id)),
        !ran ==> *final(board)==*old(board) && *final(worker)==*old(worker),
        ran ==> ({
            let r=final(worker).runs().last();
            &&& final(board).available(id) && final(board).active().is_none()
            &&& final(board).peers(old(board),id) && final(board).input(id)==old(board).input(id)
            &&& final(board).buffered(id)==r.answer
            &&& final(worker).runs()==old(worker).runs().push(r)
            &&& r.id==id && r.op==old(board).input(id)
            &&& r.before==old(worker).quota().log() && r.after==final(worker).quota().log()
            &&& r.returned_before==old(worker).quota().machine().finished()
            &&& r.returned_after==final(worker).quota().machine().finished()
            &&& r.expected==old(worker).quota().machine().potential(&r.op)
        }),
{
    let Some(job)=board.choose(id) else{return false;};
    let ghost selected=*board;
    let ready=worker.execute(job);
    board.store(ready);
    proof {
        assert forall|j:int| 0<=j<board.count() && j!=id implies #[trigger] board.rows@[j]==old(board).rows@[j] by {
            assert(board.rows@[j]==selected.rows@[j]);
            assert(selected.rows@[j]==old(board).rows@[j]);
        }
        assert(board.peers(old(board),id));
    }
    true
}

/// Public board actions preserve the outstanding operation and the completed prefix
/// required by its returning worker. They can occur during the separate mutable worker call.
pub proof fn delayed_return<R>(after:Board<R>,before:Board<R>,r:Ready<R>)
    requires before.valid(),after.valid(),before.belongs(&r),after.preserves_selection(&before),
    ensures after.belongs(&r),
{}

pub proof fn same_lane<R>(b:Board<R>,i:usize,j:usize)
    requires b.valid(),i<j<b.count(),owner(b.input(i))==owner(b.input(j)),
    ensures b.delivered(i),
        exists|x:int,y:int| 0<=x<y<b.trace().len()
            && #[trigger] b.trace()[x]==Mark::Deliver(i) && #[trigger] b.trace()[y]==Mark::Release(j,owner(b.input(j))),
{
    let a=b.rows@[i as int];let d=b.rows@[j as int];
    assert(aligned(a,i,b.trace(),b.runs()));
    assert(aligned(d,j,b.trace(),b.runs()));
    assert(b.trace()[a.delivered@]==Mark::Deliver(i));
    assert(b.trace()[d.release@]==Mark::Release(j,owner(b.input(j))));
}

pub open spec fn observe<'a,R,V>(t:Seq<Surface<'a,R>>,f:spec_fn(Surface<'a,R>)->Option<V>)->Seq<V>
    decreases t.len(),
{
    if t.len()==0 {Seq::empty()} else {
        let earlier=observe(t.drop_last(),f);
        match f(t.last()) {None=>earlier,Some(v)=>earlier.push(v)}
    }
}

pub proof fn observed_prefix<'a,R,V>(t:Seq<Surface<'a,R>>,k:int,f:spec_fn(Surface<'a,R>)->Option<V>)
    requires 0<=k<=t.len(),
    ensures observe(t.take(k),f).is_prefix_of(observe(t,f)),
    decreases t.len(),
{
    if k==t.len() {assert(t.take(k) =~= t);}
    else {
        assert(t.drop_last().take(k) =~= t.take(k));
        observed_prefix(t.drop_last(),k,f);
        let before=observe(t.take(k),f);
        let previous=observe(t.drop_last(),f);
        assert(before==previous.take(before.len() as int));
        assert(before =~= observe(t,f).take(before.len() as int));
    }
}
}

verus! {
/// Closed ownership rules out accidental rotation between distinct backend instances.
pub struct Arbiter<'a,G:TrafficOracle,P:PublicProjection,H:Digest> where G::Reply:SecondReply {
    board:Board<'a,G::Reply>, worker:Worker<'a,G,P,H>,
}

impl<'a,G:TrafficOracle,P:PublicProjection,H:Digest> Arbiter<'a,G,P,H> where G::Reply:SecondReply {
    pub closed spec fn board(&self)->Board<'a,G::Reply> {self.board}
    pub closed spec fn worker(&self)->Worker<'a,G,P,H> {self.worker}
    pub open spec fn valid(&self)->bool {self.board().valid() && self.worker().valid() && self.board().runs()==self.worker().runs()}
    pub fn new(q:Quota<G,P,H>)->(a:Self)
        requires q.valid(),
        ensures a.valid(),a.worker().quota()==q,a.board().count()==0,
    {
        let board=Board::new();
        let worker=Worker::new(q);
        proof {assert(board.runs() =~= worker.runs());}
        Self{board,worker}
    }

    pub fn release(&mut self,op:Scheduled<'a>)->(out:Option<usize>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).worker()==old(self).worker(),
            out matches Some(i) ==> final(self).board().surface()==old(self).board().surface().push(Surface::Released(i,owner(op),op)),
            out.is_none() ==> *final(self)==*old(self),
    {self.board.release(op)}

    pub fn serve(&mut self,id:usize)->(ran:bool)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).board().surface()==old(self).board().surface(),
            !ran ==> *final(self)==*old(self),ran ==> {
                let step=final(self).worker().runs().last();
                &&& final(self).board().available(id) && step.id==id
                &&& step.op==old(self).board().input(id)
                &&& final(self).worker().runs()==old(self).worker().runs().push(step)
            },
    {serve(&mut self.board,&mut self.worker,id)}

    pub fn deliver(&mut self,id:usize)->(out:Option<Answer<G::Reply>>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).worker()==old(self).worker(),
            out.is_none() ==> *final(self)==*old(self),
            out matches Some(value) ==> final(self).board().delivered(id)
                && final(self).board().surface()==old(self).board().surface().push(Surface::Replied(id,owner(final(self).board().input(id)),value))
                && (exists|n:int| 0<=n<final(self).worker().runs().len()
                    && (#[trigger] final(self).worker().runs()[n]).id==id && final(self).worker().runs()[n].answer==value),
    {self.board.deliver(id)}

    pub fn split(self)->(parts:(Board<'a,G::Reply>,Worker<'a,G,P,H>))
        requires self.valid(),
        ensures parts.0==self.board(),parts.1==self.worker(),parts.0.valid(),parts.1.valid(),parts.0.runs()==parts.1.runs(),
    {(self.board,self.worker)}
}

impl<'a,G:TrafficOracle,P:PublicProjection,H:Digest> Worker<'a,G,P,H> where G::Reply:SecondReply {
    pub fn counts(&self)->(v:[usize;7])
        requires self.valid(),
        ensures forall|ch:Input| first::flight_history::query_driver::traffic(ch) ==>
            v@[first::flight_history::ordinal(ch) as int]==#[trigger] first::flight_history::query_driver::calls(self.quota().log(),ch),
    {self.q.counts()}
}

/// This deterministic test backend has one shared bit. Distinct addresses can yield different replies
/// under a change of servicing order, even when both calls are individually eligible.
pub struct SharedBit { seen:bool }
impl SharedBit {
    pub closed spec fn seen(&self)->bool {self.seen}
    pub fn new()->(v:Self) ensures !v.seen(), {Self{seen:false}}
    pub fn respond(&mut self,call:Call,p:FirstFlight)->(out:FirstFlight)
        requires call.channel==Input::ResponderFlight,
        ensures final(self).seen(),out.key==p.key,out.tag[0]==if old(self).seen() {1u8} else {0u8},
    {
        let tag=if self.seen { [1u8;16] } else { [0u8;16] };
        self.seen=true; FirstFlight{key:p.key,tag}
    }
}

pub fn noncommuting(a:Call,b:Call,x:FirstFlight,y:FirstFlight)->(outputs:(FirstFlight,FirstFlight))
    requires a.channel==Input::ResponderFlight,b.channel==Input::ResponderFlight,a.context!=b.context,
    ensures outputs.0.key==x.key,outputs.1.key==x.key,outputs.0.tag[0]==0,outputs.1.tag[0]==1,outputs.0!=outputs.1,
{
    let mut forward=SharedBit::new(); let a_first=forward.respond(a,x); forward.respond(b,y);
    let mut reverse=SharedBit::new(); reverse.respond(b,y); let a_second=reverse.respond(a,x);
    (a_first,a_second)
}
}

verus! {
/// Both requests are already released. Choose either service order, but expose the caller's
/// left/right delivery order. Actual service outputs stay attached to their own handles.
pub fn two<'a,G:TrafficOracle,P:PublicProjection,H:Digest>(
    board:&mut Board<'a,G::Reply>,worker:&mut Worker<'a,G,P,H>, left:usize,right:usize,reverse:bool,
)->(replies:(Answer<G::Reply>,Answer<G::Reply>)) where G::Reply:SecondReply
    requires old(board).valid(),old(worker).valid(),old(board).runs()==old(worker).runs(),
        old(board).active().is_none(),left<old(board).count(),right<old(board).count(),left!=right,
        old(board).waiting(left),old(board).waiting(right),
    ensures final(board).valid(),final(worker).valid(),final(board).runs()==final(worker).runs(),
        final(board).delivered(left),final(board).delivered(right),
        final(board).surface()==old(board).surface()
            .push(Surface::Replied(left,owner(old(board).input(left)),replies.0))
            .push(Surface::Replied(right,owner(old(board).input(right)),replies.1)),
        ({
            let n=old(worker).runs().len() as int;
            let x=final(worker).runs()[n]; let y=final(worker).runs()[n+1];
            &&& final(worker).runs()==old(worker).runs().push(x).push(y)
            &&& x.id==if reverse {right} else {left}
            &&& y.id==if reverse {left} else {right}
            &&& x.op==old(board).input(x.id) && y.op==old(board).input(y.id)
            &&& x.after==y.before && x.returned_after==y.returned_before
            &&& replies==if reverse {(y.answer,x.answer)} else {(x.answer,y.answer)}
        }),
{
    let (a,b)=if reverse {(right,left)} else {(left,right)};
    let first=serve(board,worker,a);
    assert(first);
    assert(board.rows@[b as int]==old(board).rows@[b as int]);
    let ghost middle=*board;
    let ghost x=worker.runs().last();
    assert(x.op==old(board).input(a));
    assert(board.buffered(a)==x.answer);
    let second=serve(board,worker,b);
    assert(second);
    assert(board.rows@[a as int]==middle.rows@[a as int]);
    let ghost both=*board;
    let ghost y=worker.runs().last();
    assert(y.op==old(board).input(b));
    assert(worker.runs()==old(worker).runs().push(x).push(y));
    assert(worker.runs()[old(worker).runs().len() as int]==x);
    assert(worker.runs()[old(worker).runs().len() as int+1]==y);
    assert(board.buffered(a)==x.answer && board.buffered(b)==y.answer);
    assert(board.input(left)==old(board).input(left) && board.input(right)==old(board).input(right));
    let l=board.deliver(left).unwrap();
    assert(board.rows@[right as int]==both.rows@[right as int]);
    let ghost left_returned=*board;
    let r=board.deliver(right).unwrap();
    assert(board.rows@[left as int]==left_returned.rows@[left as int]);
    assert(l==both.buffered(left));
    assert(r==both.buffered(right));
    assert(board.surface()==old(board).surface().push(Surface::Replied(left,owner(old(board).input(left)),l))
                .push(Surface::Replied(right,owner(old(board).input(right)),r)));
    (l,r)
}
}

verus! {
pub proof fn backend_segment<'a,R>(r:Run<'a,R>)
    requires faithful(r),
    ensures if r.returned_before==r.returned_after {
        r.before==r.after && pending::transcript(r.returned_before,None)==pending::transcript(r.returned_after,None)
    } else {
        let actual=r.returned_after.last();
        &&& Some(actual.call.channel)==r.expected && r.after==r.before.push(actual.call)
        &&& pending::transcript(r.returned_after,None)==pending::transcript(r.returned_before,None)
            .push(pending::Event::Issue(actual.call)).push(pending::Event::Return(actual))
    },
{
    pending::returned_segment(r.returned_before,r.returned_after);
}
}
