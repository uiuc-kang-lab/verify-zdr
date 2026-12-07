verus! {
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Choice { Wait, Serve(usize), Deliver(usize) }

pub enum Turn<R> { Wait, Served(usize,bool), Delivered(usize,Option<Answer<R>>) }
impl<R> Turn<R> {
    pub open spec fn choice(&self)->Choice {
        match self {Turn::Wait=>Choice::Wait,Turn::Served(i,_)=>Choice::Serve(*i),
                   Turn::Delivered(i,_)=>Choice::Deliver(*i)}
    }
}

/// A rule chooses both hidden service and external delivery from one earlier management history.
pub trait Selector {
    spec fn decision(seed:u64,past:Seq<Mark>)->Choice;
    fn select(seed:u64,past:&[Mark])->(c:Choice)
        ensures c==Self::decision(seed,past@);
}

pub struct Causal<'a,G:TrafficOracle,P:PublicProjection,H:Digest,T:Selector> where G::Reply:SecondReply {
    arbiter:Arbiter<'a,G,P,H>, seed:u64, policy:std::marker::PhantomData<T>,
}

impl<'a,G:TrafficOracle,P:PublicProjection,H:Digest,T:Selector> Causal<'a,G,P,H,T> where G::Reply:SecondReply {
    pub closed spec fn arbiter(&self)->Arbiter<'a,G,P,H> {self.arbiter}
    pub closed spec fn seed(&self)->u64 {self.seed}
    pub open spec fn valid(&self)->bool {self.arbiter().valid()}
    pub fn new(q:Quota<G,P,H>,seed:u64)->(s:Self)
        requires q.valid(),
        ensures s.valid(),s.seed()==seed,s.arbiter().worker().quota()==q,s.arbiter().board().count()==0,
    {Self{arbiter:Arbiter::new(q),seed,policy:std::marker::PhantomData}}

    pub fn release(&mut self,op:Scheduled<'a>)->(id:Option<usize>)
        requires old(self).valid(), ensures final(self).valid(),final(self).seed()==old(self).seed(),
            id matches Some(i) ==> final(self).arbiter().board().surface()==old(self).arbiter().board().surface().push(Surface::Released(i,owner(op),op)),
            id.is_none() ==> *final(self)==*old(self),
    {self.arbiter.release(op)}

    pub fn turn(&mut self)->(out:Turn<G::Reply>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).seed()==old(self).seed(),
            out.choice()==T::decision(old(self).seed(),old(self).arbiter().board().trace()),
            match out {
                Turn::Wait | Turn::Served(_,false) | Turn::Delivered(_,None)=>*final(self)==*old(self),
                Turn::Served(id,true)=>{
                    let before=old(self).arbiter(); let after=final(self).arbiter();
                    let r=after.worker().runs().last();
                    &&& after.board().available(id) && r.id==id && r.op==before.board().input(id)
                    &&& after.worker().runs()==before.worker().runs().push(r)
                    &&& after.board().surface()==before.board().surface()
                },
                Turn::Delivered(id,Some(value))=>{
                    let before=old(self).arbiter(); let after=final(self).arbiter();
                    &&& after.board().surface()==before.board().surface().push(Surface::Replied(id,owner(after.board().input(id)),value))
                    &&& after.worker()==before.worker() && after.board().delivered(id)
                    &&& exists|n:int| 0<=n<after.worker().runs().len()
                        && (#[trigger] after.worker().runs()[n]).id==id && after.worker().runs()[n].answer==value
                },
            },
    {
        match T::select(self.seed,self.arbiter.board.marks()) {
            Choice::Wait=>Turn::Wait,
            Choice::Serve(id)=>Turn::Served(id,self.arbiter.serve(id)),
            Choice::Deliver(id)=>Turn::Delivered(id,self.arbiter.deliver(id)),
        }
    }
}

/// Fixture rule for two releases. Seed parity selects either hidden service order while
/// the public observer receives handle 1 followed by handle 0.
pub struct TwoHandles;
impl Selector for TwoHandles {
    open spec fn decision(seed:u64,past:Seq<Mark>)->Choice {
        if past.len()==2 {Choice::Serve((seed%2) as usize)}
        else if past.len()==4 {Choice::Serve((1-seed%2) as usize)}
        else if past.len()==6 {Choice::Deliver(1)}
        else if past.len()==7 {Choice::Deliver(0)}
        else {Choice::Wait}
    }
    fn select(seed:u64,past:&[Mark])->(c:Choice) {
        match past.len() {
            2=>Choice::Serve((seed%2) as usize),4=>Choice::Serve(1-(seed%2) as usize),
            6=>Choice::Deliver(1),7=>Choice::Deliver(0),_=>Choice::Wait,
        }
    }
}
}
