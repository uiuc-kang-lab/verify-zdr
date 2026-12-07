// Public release and delivery can overlap across owners while one worker owns the actual Quota.
verus! {

#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Owner { Control, Client(usize), Server(usize) }

fn same(a:Owner,b:Owner)->(yes:bool)
    ensures yes==(a==b),
{
    match (a,b) {
        (Owner::Control,Owner::Control)=>true,
        (Owner::Client(i),Owner::Client(j))|(Owner::Server(i),Owner::Server(j))=>i==j,
        _=>false,
    }
}

pub open spec fn owner(op:Scheduled) -> Owner {
    match op {
        Scheduled::Setup(_) => Owner::Control,
        Scheduled::Initiate(i)|Scheduled::WriteFirst(i,_)|Scheduled::FirstFlush(i,_) => Owner::Client(i),
        Scheduled::Open(i)|Scheduled::ReadFirst(i,_)|Scheduled::Respond(i) => Owner::Server(i),
        Scheduled::Application(Side::Client,i,_) => Owner::Client(i),
        Scheduled::Application(Side::Server,i,_) => Owner::Server(i),
    }
}

fn address(op:&Scheduled) -> (a:Owner)
    ensures a==owner(*op),
{
    match op {
        Scheduled::Setup(_) => Owner::Control,
        Scheduled::Initiate(i)|Scheduled::WriteFirst(i,_)|Scheduled::FirstFlush(i,_) => Owner::Client(*i),
        Scheduled::Open(i)|Scheduled::ReadFirst(i,_)|Scheduled::Respond(i) => Owner::Server(*i),
        Scheduled::Application(Side::Client,i,_) => Owner::Client(*i),
        Scheduled::Application(Side::Server,i,_) => Owner::Server(*i),
    }
}

#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Mark { Release(usize,Owner), Select(usize), Store(usize), Deliver(usize) }
pub type Answer<R> = Option<PublicStep<R>>;

pub struct Run<'a,R> {
    pub id:usize, pub op:Scheduled<'a>, pub answer:Answer<R>,
    pub before:Seq<Call>, pub after:Seq<Call>, pub expected:Option<Input>,
    pub returned_before:Seq<pending::Return>, pub returned_after:Seq<pending::Return>,
}

pub open spec fn faithful<R>(r:Run<R>) -> bool {
    &&& may_append(r.before,r.after,r.expected)
    &&& pending::calls(r.returned_before)==r.before && pending::calls(r.returned_after)==r.after
    &&& pending::extends(r.returned_before,r.returned_after)
    &&& (r.returned_after!=r.returned_before ==> {
        let completed=r.returned_after.last();
        &&& r.after==r.before.push(completed.call)
        &&& r.expected==Some(completed.call.channel)
    })
    &&& r.answer.is_none() ==> r.after==r.before
}

pub open spec fn linked<R>(history:Seq<Run<R>>,initial:Seq<Call>,now:Seq<Call>,
    initial_returned:Seq<pending::Return>,now_returned:Seq<pending::Return>) -> bool {
    &&& (if history.len()==0 { initial } else { history.last().after }) == now
    &&& (if history.len()==0 { initial_returned } else { history.last().returned_after }) == now_returned
    &&& forall|i:int| 0<=i<history.len() ==> {
        let r=#[trigger] history[i];
        &&& faithful(r)
        &&& r.before==if i==0 {initial} else {history[i-1].after}
        &&& r.returned_before==if i==0 {initial_returned} else {history[i-1].returned_after}
    }
}

/// A worker owns one non-cloned quota for its whole lifetime.
pub struct Worker<'a,G:TrafficOracle,P:PublicProjection,H:Digest> where G::Reply:SecondReply {
    q:Quota<G,P,H>,
    initial:Ghost<Seq<Call>>, initial_returned:Ghost<Seq<pending::Return>>,
    history:Ghost<Seq<Run<'a,G::Reply>>>,
}

pub struct Job<'a,R> {
    id:usize, op:Scheduled<'a>, prefix:Ghost<Seq<Run<'a,R>>>,
}
pub struct Ready<'a,R> {
    id:usize, answer:Answer<R>, step:Ghost<Run<'a,R>>, prefix:Ghost<Seq<Run<'a,R>>>,
}

impl<'a,R> Job<'a,R> {
    pub closed spec fn id(&self)->usize {self.id}
    pub closed spec fn op(&self)->Scheduled<'a> {self.op}
    pub closed spec fn prefix(&self)->Seq<Run<'a,R>> {self.prefix@}
}
impl<'a,R> Ready<'a,R> {
    pub closed spec fn step(&self)->Run<'a,R> {self.step@}
    pub closed spec fn prefix(&self)->Seq<Run<'a,R>> {self.prefix@}
    pub closed spec fn genuine(&self)->bool {
        self.step().id==self.id && self.step().answer==self.answer && faithful(self.step())
    }
}

impl<'a,G:TrafficOracle,P:PublicProjection,H:Digest> Worker<'a,G,P,H> where G::Reply:SecondReply {
    pub closed spec fn quota(&self)->Quota<G,P,H> {self.q}
    pub closed spec fn runs(&self)->Seq<Run<'a,G::Reply>> {self.history@}
    pub closed spec fn initial(&self)->Seq<Call> {self.initial@}
    pub closed spec fn initial_returned(&self)->Seq<pending::Return> {self.initial_returned@}
    pub open spec fn valid(&self)->bool {
        self.quota().valid() && linked(self.runs(),self.initial(),self.quota().log(),self.initial_returned(),self.quota().machine().finished())
    }
    pub fn new(q:Quota<G,P,H>)->(w:Self)
        requires q.valid(),
        ensures w.valid(),w.quota()==q,w.initial()==q.log(),w.runs().len()==0,
    { Self{initial:Ghost(q.log()),initial_returned:Ghost(q.machine().finished()),q,history:Ghost(Seq::empty())} }

    pub fn execute(&mut self,job:Job<'a,G::Reply>)->(ready:Ready<'a,G::Reply>)
        requires old(self).valid(), job.prefix()==old(self).runs(),
        ensures final(self).valid(),final(self).initial()==old(self).initial(),
            ready.genuine(),ready.prefix()==job.prefix(),ready.step().id==job.id(),ready.step().op==job.op(),
            ready.step().before==old(self).quota().log(),ready.step().after==final(self).quota().log(),
            ready.step().answer.is_some()==!final(self).quota().stopped(),
            ready.step().expected==old(self).quota().machine().potential(&job.op()),
            ready.step().returned_before==old(self).quota().machine().finished(),
            ready.step().returned_after==final(self).quota().machine().finished(),
            final(self).runs()==old(self).runs().push(ready.step()),
            old(self).quota().stopped() ==> ready.step().answer.is_none(),
    {
        proof { self.q.machine().completion_ledger(); }
        let ghost expected=self.q.machine().potential(&job.op);
        let ghost offered=job.op;
        let answer=self.q.tick(job.op);
        proof {
            self.q.machine().completion_ledger();
            if old(self).quota().machine().finished()!=self.q.machine().finished() {
                pending::finish(old(self).quota().machine().finished(),self.q.machine().finished().last());
            }
        }
        let ghost row=Run{id:job.id,op:offered,answer,before:old(self).quota().log(),after:self.q.log(),expected,
            returned_before:old(self).quota().machine().finished(),returned_after:self.q.machine().finished()};
        self.history=Ghost(self.runs().push(row));
        proof {
            assert forall|i:int| 0<=i<self.runs().len() implies {
                let r=#[trigger] self.runs()[i];
                &&& faithful(r)
                &&& r.before==if i==0 {self.initial()} else {self.runs()[i-1].after}
                &&& r.returned_before==if i==0 {self.initial_returned()} else {self.runs()[i-1].returned_after}
            } by {
                if i<old(self).runs().len() { assert(self.runs()[i]==old(self).runs()[i]); }
                if i>0 { assert(self.runs()[i-1]==old(self).runs()[i-1]); }
            }
        }
        Ready{id:job.id,answer,step:Ghost(row),prefix:job.prefix}
    }
}

enum State<'a,R> { Waiting(Scheduled<'a>), Working, Available(Answer<R>), Delivered }
struct Slot<'a,R> {
    owner:Owner, state:State<'a,R>, op:Ghost<Scheduled<'a>>, release:Ghost<int>,
    selected:Ghost<int>, stored:Ghost<int>, delivered:Ghost<int>, run:Ghost<Option<int>>,
}

pub enum Surface<'a,R> { Released(usize,Owner,Scheduled<'a>), Replied(usize,Owner,Answer<R>) }

pub struct Board<'a,R> {
    surface:Ghost<Seq<Surface<'a,R>>>, rows:Vec<Slot<'a,R>>, active:Option<usize>, events:Vec<Mark>, history:Ghost<Seq<Run<'a,R>>>,
}

pub open spec fn at(t:Seq<Mark>,i:int,e:Mark)->bool { 0<=i<t.len() && t[i]==e }

spec fn aligned<'a,R>(s:Slot<'a,R>,id:usize,t:Seq<Mark>,h:Seq<Run<'a,R>>)->bool {
    &&& owner(s.op@)==s.owner
    &&& at(t,s.release@,Mark::Release(id,s.owner))
    &&& (s.state matches State::Waiting(op) ==> op==s.op@)
    &&& (!(s.state is Waiting) ==> s.release@<s.selected@ && at(t,s.selected@,Mark::Select(id)))
    &&& (s.state is Available || s.state is Delivered) ==> {
        &&& s.selected@<s.stored@ && at(t,s.stored@,Mark::Store(id))
        &&& s.run@ matches Some(n) && 0<=n<h.len() && h[n].id==id && h[n].op==s.op@
        &&& s.state matches State::Available(value) ==> h[s.run@.unwrap()].answer==value
    }
    &&& s.state is Delivered ==> s.stored@<s.delivered@ && at(t,s.delivered@,Mark::Deliver(id))
}

impl<'a,R> Board<'a,R> {
    pub closed spec fn surface(&self)->Seq<Surface<'a,R>> {self.surface@}
    pub closed spec fn trace(&self)->Seq<Mark> {self.events@}
    pub fn marks(&self)->(entries:&[Mark])
        ensures entries@==self.trace(),
    {self.events.as_slice()}
    pub closed spec fn runs(&self)->Seq<Run<'a,R>> {self.history@}
    pub closed spec fn count(&self)->nat {self.rows.len() as nat}
    pub closed spec fn input(&self,id:usize)->Scheduled<'a> {self.rows@[id as int].op@}
    pub closed spec fn buffered(&self,id:usize)->Answer<R> {
        match self.rows@[id as int].state { State::Available(v)=>v, _=>None }
    }
    pub closed spec fn peers(&self,earlier:&Self,id:usize)->bool {
        self.count()==earlier.count() && forall|j:int| 0<=j<self.count() && j!=id ==> #[trigger] self.rows@[j]==earlier.rows@[j]
    }
    pub closed spec fn active(&self)->Option<usize> {self.active}
    pub closed spec fn delivered(&self,id:usize)->bool {self.rows@[id as int].state is Delivered}
    pub closed spec fn waiting(&self,id:usize)->bool {self.rows@[id as int].state is Waiting}
    pub closed spec fn available(&self,id:usize)->bool {self.rows@[id as int].state is Available}
    pub closed spec fn valid(&self)->bool {
        &&& self.active matches Some(id) ==> id<self.count() && self.rows@[id as int].state is Working
        &&& forall|i:int| 0<=i<self.count() ==> {
            let row=#[trigger] self.rows@[i];
            &&& aligned(row,i as usize,self.trace(),self.runs())
            &&& (row.state is Working ==> self.active==Some(i as usize))
        }
        &&& forall|i:int,j:int| 0<=i<j<self.count() && (#[trigger] self.rows@[i]).owner==(#[trigger] self.rows@[j]).owner ==>
            self.rows@[i].state is Delivered && self.rows@[i].delivered@ < self.rows@[j].release@
    }

    pub fn new()->(b:Self)
        ensures b.valid(),b.trace().len()==0,b.surface().len()==0,b.runs().len()==0,b.count()==0,b.active().is_none(),
    {Self{surface:Ghost(Seq::empty()),rows:Vec::new(),active:None,events:Vec::new(),history:Ghost(Seq::empty())}}

    fn busy(&self,who:Owner)->(yes:bool)
        ensures yes==(exists|i:int| 0<=i<self.count() && (#[trigger] self.rows@[i]).owner==who && !(self.rows@[i].state is Delivered)),
    {
        let mut i=0;
        while i<self.rows.len()
            invariant i<=self.rows.len(),
                forall|j:int| 0<=j<i && (#[trigger] self.rows@[j]).owner==who ==> self.rows@[j].state is Delivered,
            decreases self.rows.len()-i,
        {
            if same(self.rows[i].owner,who) && !matches!(self.rows[i].state,State::Delivered) {
                assert(self.rows@[i as int].owner==who);
                assert(exists|j:int| 0<=j<self.count() && (#[trigger] self.rows@[j]).owner==who && !(self.rows@[j].state is Delivered));
                return true;
            }
            assert forall|j:int| 0<=j<i+1 && (#[trigger] self.rows@[j]).owner==who implies self.rows@[j].state is Delivered by {
                if j==i { assert(self.rows@[i as int].state is Delivered); }
            }
            i+=1;
        }
        false
    }

    pub open spec fn preserves_selection(&self,before:&Self)->bool {
        &&& self.runs()==before.runs() && self.active()==before.active()
        &&& before.active() matches Some(i) ==> i<self.count() && self.input(i)==before.input(i)
    }

    pub fn release(&mut self, op:Scheduled<'a>)->(id:Option<usize>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).preserves_selection(old(self)),
            id.is_none() ==> *final(self)==*old(self),
            id matches Some(i) ==> i==old(self).count() && final(self).count()==i+1
                && final(self).input(i)==op && final(self).waiting(i)
                && final(self).surface()==old(self).surface().push(Surface::Released(i,owner(op),op))
                && final(self).trace()==old(self).trace().push(Mark::Release(i,owner(op))),
    {
        let who=address(&op);
        if self.busy(who) || self.rows.len()==usize::MAX { return None; }
        let i=self.rows.len();
        let row=Slot{owner:who,op:Ghost(op),state:State::Waiting(op),release:Ghost(self.trace().len() as int),
            selected:Ghost(-1),stored:Ghost(-1),delivered:Ghost(-1),run:Ghost(None)};
        self.events.push(Mark::Release(i,who));
        self.surface=Ghost(self.surface().push(Surface::Released(i,who,row.op@)));
        self.rows.push(row);
        proof {
            assert forall|j:int| 0<=j<self.count() implies {
                let r=#[trigger] self.rows@[j];
                &&& aligned(r,j as usize,self.trace(),self.runs())
                &&& (r.state is Working ==> self.active==Some(j as usize))
            } by {if j<i { assert(self.rows@[j]==old(self).rows@[j]); }}
            assert forall|j:int,k:int| 0<=j<k<self.count() && (#[trigger] self.rows@[j]).owner==(#[trigger] self.rows@[k]).owner implies
                self.rows@[j].state is Delivered && self.rows@[j].delivered@<self.rows@[k].release@ by {
                assert(self.rows@[j]==old(self).rows@[j]);
                if k<i {assert(self.rows@[k]==old(self).rows@[k]);}
                else {assert(aligned(old(self).rows@[j],j as usize,old(self).trace(),self.runs()));}
            }
        }
        Some(i)
    }

    pub fn choose(&mut self,id:usize)->(job:Option<Job<'a,R>>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).runs()==old(self).runs(),final(self).surface()==old(self).surface(),
            job.is_some()==(old(self).active().is_none() && id<old(self).count() && old(self).waiting(id)),
            job.is_none() ==> *final(self)==*old(self),
            job matches Some(j) ==> final(self).peers(old(self),id) && j.id()==id && j.op()==old(self).input(id) && j.prefix()==old(self).runs()
                && final(self).input(id)==old(self).input(id) && final(self).active()==Some(id) && final(self).trace()==old(self).trace().push(Mark::Select(id)),
    {
        if self.active.is_some() || id>=self.rows.len() || !matches!(self.rows[id].state,State::Waiting(_)) {return None;}
        let at=Ghost(self.trace().len() as int);
        let mut oldstate=State::Working;
        std::mem::swap(&mut self.rows[id].state,&mut oldstate);
        let State::Waiting(op)=oldstate else {proof{assert(false);} return None;};
        self.rows[id].selected=at;
        self.active=Some(id);
        self.events.push(Mark::Select(id));
        proof { assert(self.trace().drop_last() =~= old(self).trace()); self.check_update(old(self),id); }
        Some(Job{id,op,prefix:Ghost(self.runs())})
    }

    pub open spec fn belongs(&self,r:&Ready<'a,R>)->bool {
        &&& r.genuine() && r.prefix()==self.runs()
        &&& self.active()==Some(r.step().id) && r.step().id<self.count() && r.step().op==self.input(r.step().id)
    }

    pub fn store(&mut self,r:Ready<'a,R>)
        requires old(self).valid(),old(self).belongs(&r),
        ensures final(self).valid(),final(self).active().is_none(),final(self).available(r.step().id),
            final(self).peers(old(self),r.step().id), final(self).buffered(r.step().id)==r.step().answer,
            final(self).input(r.step().id)==old(self).input(r.step().id),
            final(self).surface()==old(self).surface(),
            final(self).runs()==old(self).runs().push(r.step()),
            final(self).trace()==old(self).trace().push(Mark::Store(r.step().id)),
    {
        let i=r.id;
        self.rows[i].state=State::Available(r.answer);
        self.rows[i].stored=Ghost(self.trace().len() as int);
        self.rows[i].run=Ghost(Some(self.runs().len() as int));
        self.history=Ghost(self.runs().push(r.step@));
        self.events.push(Mark::Store(i));
        self.active=None;
        proof { assert(self.trace().drop_last() =~= old(self).trace()); assert(self.runs().drop_last() =~= old(self).runs()); self.check_update(old(self),i); }
    }

    pub fn deliver(&mut self,id:usize)->(out:Option<Answer<R>>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).preserves_selection(old(self)),
            out.is_some()==(id<old(self).count() && old(self).available(id)),
            out.is_none() ==> *final(self)==*old(self),
            out matches Some(answer) ==> final(self).delivered(id) && final(self).peers(old(self),id) && final(self).input(id)==old(self).input(id) && answer==old(self).buffered(id)
                && final(self).surface()==old(self).surface().push(Surface::Replied(id,owner(final(self).input(id)),answer))
                && final(self).trace()==old(self).trace().push(Mark::Deliver(id))
                && (exists|i:int| 0<=i<final(self).runs().len() && (#[trigger] final(self).runs()[i]).id==id
                    && final(self).runs()[i].op==final(self).input(id) && final(self).runs()[i].answer==answer),
    {
        if id>=self.rows.len() || !matches!(self.rows[id].state,State::Available(_)) {return None;}
        let t=Ghost(self.trace().len() as int);
        let mut previous=State::Delivered;
        std::mem::swap(&mut self.rows[id].state,&mut previous);
        let State::Available(value)=previous else {proof{assert(false);}return None;};
        self.rows[id].delivered=t;
        self.surface=Ghost(self.surface().push(Surface::Replied(id,self.rows@[id as int].owner,value)));
        self.events.push(Mark::Deliver(id));
        proof {
            assert(self.trace().drop_last() =~= old(self).trace());
            self.check_update(old(self),id);
            let j=self.rows@[id as int].run@.unwrap();
            assert(self.runs()[j].id==id);
        }
        Some(value)
    }

    proof fn check_update(&self,prev:&Self,id:usize)
        requires prev.valid(),self.count()==prev.count(),id<self.count(),
            self.trace().len()==prev.trace().len()+1,self.trace().drop_last()==prev.trace(),
            self.runs()==prev.runs() || (self.runs().len()>0 && self.runs().drop_last()==prev.runs()),
            forall|i:int| 0<=i<self.count() && i!=id ==> #[trigger] self.rows@[i]==prev.rows@[i],
            aligned(self.rows@[id as int],id,self.trace(),self.runs()),
            self.rows@[id as int].owner==prev.rows@[id as int].owner,
            self.rows@[id as int].release@==prev.rows@[id as int].release@,
            !(prev.rows@[id as int].state is Delivered),
            self.rows@[id as int].state is Working ==> self.active()==Some(id),
            self.active() matches Some(a) ==> a<self.count() && self.rows@[a as int].state is Working,
            forall|a:usize| prev.active()==Some(a) && a!=id ==> self.active()==Some(a),
        ensures self.valid(),
    {
        assert forall|i:int| 0<=i<self.count() implies {
            let r=#[trigger] self.rows@[i];
            &&& aligned(r,i as usize,self.trace(),self.runs())
            &&& (r.state is Working ==> self.active==Some(i as usize))
        } by {
            if i!=id {
                let r=prev.rows@[i];
                assert(aligned(r,i as usize,prev.trace(),prev.runs()));
                if let Some(k)=r.run@ { if 0<=k<prev.runs().len() {assert(self.runs()[k]==prev.runs()[k]);} }
                assert(aligned(r,i as usize,self.trace(),self.runs()));
            }
        }
        assert forall|i:int,j:int| 0<=i<j<self.count() && (#[trigger] self.rows@[i]).owner==(#[trigger] self.rows@[j]).owner implies
            self.rows@[i].state is Delivered && self.rows@[i].delivered@<self.rows@[j].release@ by {
            assert(prev.rows@[i].owner==prev.rows@[j].owner);
        }
    }

    pub proof fn order(&self,id:usize)
        requires self.valid(),id<self.count(),self.delivered(id),
        ensures exists|r:int,s:int,k:int,d:int| 0<=r<s<k<d<self.trace().len() &&
            #[trigger] self.trace()[r]==Mark::Release(id,owner(self.input(id))) &&
            #[trigger] self.trace()[s]==Mark::Select(id) && #[trigger] self.trace()[k]==Mark::Store(id) &&
            #[trigger] self.trace()[d]==Mark::Deliver(id),
    {
        let row=self.rows@[id as int];
        assert(aligned(row,id,self.trace(),self.runs()));
        assert(self.trace()[row.release@]==Mark::Release(id,owner(self.input(id))));
    }
}
}
