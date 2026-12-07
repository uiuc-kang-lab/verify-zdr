// Staged in the inference crate, shared by its four production cancellation sites.
use vstd::prelude::*;
verus! {
/// The owner of this scheduling port authorizes the next decision when called.
/// None means no decision is available. No request, model data or future event
/// is passed to the scheduling port.
pub open spec fn authorized_at(plan:Option<Seq<bool>>,index:nat,value:Option<bool>)->bool {
    match plan {None=>true,Some(t)=>value==if index<t.len(){Some(t[index as int])}else{None}}
}
pub open spec fn recorded(plan:Option<Seq<bool>>,history:Seq<Option<bool>>)->bool {
    forall|i:int| 0<=i<history.len() ==> authorized_at(plan,i as nat,#[trigger] history[i])
}
pub trait NextPoll {
    spec fn ready(&self)->bool;
    /// Ghost-only. A live adaptive port may use None. A recorded port fixes its
    /// exact prior-authorized sequence here without exposing it to executable code.
    spec fn plan(&self)->Option<Seq<bool>>;
    spec fn events(&self)->Seq<Option<bool>>;
    fn next(&mut self)->(decision:Option<bool>)
        requires old(self).ready(),
        ensures final(self).ready(),final(self).plan()==old(self).plan(),
            authorized_at(old(self).plan(),old(self).events().len(),decision),
            final(self).events()==old(self).events().push(decision);
}

#[derive(PartialEq,Eq,Clone,Copy)]
pub enum Phase { Active, Cancelled, Missing }

pub open spec fn trace_ok(events:Seq<Option<bool>>,state:Phase)->bool {
    &&& forall|i:int| 0<=i<events.len() && (state==Phase::Active || i+1<events.len())
        ==> #[trigger] events[i]==Some(false)
    &&& state==Phase::Cancelled ==> events.len()>0 && events.last()==Some(true)
    &&& state==Phase::Missing ==> events.len()>0 && events.last().is_none()
}

pub struct Polls<S:NextPoll> {
    source:S, initial:Ghost<Seq<Option<bool>>>, seen:Ghost<Seq<Option<bool>>>, phase:Phase,
}
impl<S:NextPoll> Polls<S> {
    pub closed spec fn start(&self)->Seq<Option<bool>> {self.initial@}
    pub closed spec fn plan(&self)->Option<Seq<bool>> {self.source.plan()}
    pub closed spec fn seen(&self)->Seq<Option<bool>> {self.seen@}
    pub closed spec fn issued(&self)->Seq<Option<bool>> {self.source.events()}
    pub closed spec fn state(&self)->Phase {self.phase}
    pub closed spec fn valid(&self)->bool {
        self.source.ready() && recorded(self.plan(),self.issued()) && self.issued()==self.start()+self.seen() && trace_ok(self.seen(),self.state())
    }
    pub open spec fn follows(&self,old:Self)->bool {
        self.valid() && self.plan()==old.plan() && self.start()==old.start() && old.seen().is_prefix_of(self.seen())
    }
    pub proof fn chain(&self,b:Self,a:Self)
        requires self.follows(b),b.follows(a),
        ensures self.follows(a),
    { assert(a.seen() =~= self.seen().take(a.seen().len() as int)); }
    pub proof fn describe(&self)
        requires self.valid(),
        ensures self.issued()==self.start()+self.seen(),trace_ok(self.seen(),self.state()),recorded(self.plan(),self.issued()),
    {}
    pub fn new(source:S)->(q:Self)
        requires source.ready(), recorded(source.plan(),source.events()),
        ensures q.valid(),q.state()==Phase::Active,q.seen().len()==0,q.start()==source.events(),q.issued()==source.events(),q.plan()==source.plan(),
    {
        let ghost start=source.events();
        Polls{source,initial:Ghost(start),seen:Ghost(Seq::empty()),phase:Phase::Active}
    }
    pub fn poll(&mut self)->(stop:bool)
        requires old(self).valid(),old(self).state()==Phase::Active,
        ensures final(self).follows(*old(self)),
            final(self).seen()==old(self).seen().push(final(self).seen().last()),
            final(self).issued()==old(self).issued().push(final(self).seen().last()),
            stop==(final(self).state()!=Phase::Active),
            stop==(final(self).seen().last()!=Some(false)),
    {
        let next=self.source.next();
        let ghost was=self.seen();
        proof {self.seen=Ghost(was.push(next));
            assert((self.start()+was).push(next) =~= self.start()+was.push(next));
            assert(was =~= self.seen().take(was.len() as int));
            assert forall|i:int| 0<=i<self.issued().len() implies authorized_at(self.plan(),i as nat,#[trigger] self.issued()[i]) by {
                if i<old(self).issued().len() {assert(self.issued()[i]==old(self).issued()[i]);}
            }
        }
        match next {
            Some(false)=>false,
            Some(true)=>{self.phase=Phase::Cancelled;true},
            None=>{self.phase=Phase::Missing;true},
        }
    }
    pub fn exhausted(&self)->(v:bool) ensures v==(self.state()==Phase::Missing), {matches!(self.phase,Phase::Missing)}
}

/// A finite private recording of already authorized decisions. The live
/// continuation itself takes the more general online NextPoll interface.
pub struct Tape<'a> {decisions:&'a[bool],cursor:usize,answered:Ghost<Seq<Option<bool>>>}
impl<'a> Tape<'a> {
    pub closed spec fn steps(&self)->Seq<bool> {self.decisions@}
    pub closed spec fn cursor(&self)->nat {self.cursor as nat}
    pub fn new(decisions:&'a[bool])->(s:Self)
        ensures s.ready(),s.plan()==Some(decisions@),s.steps()==decisions@,s.cursor()==0,s.events().len()==0,
    {Tape{decisions,cursor:0,answered:Ghost(Seq::empty())}}
    pub fn read(&mut self)->(r:Option<bool>)
        ensures final(self).steps()==old(self).steps(),
            r==(if old(self).cursor()<old(self).steps().len(){Some(old(self).steps()[old(self).cursor() as int])}else{None}),
            final(self).cursor()==old(self).cursor()+if r.is_some(){1nat}else{0nat},
            final(self).events()==old(self).events().push(r),
    {
        let r=if self.cursor<self.decisions.len(){let b=self.decisions[self.cursor];self.cursor+=1;Some(b)}else{None};
        proof {self.answered=Ghost(self.answered@.push(r));}
        r
    }
}
impl NextPoll for Tape<'_> {
    closed spec fn ready(&self)->bool {
        self.cursor()==if self.events().len()<self.steps().len(){self.events().len()}else{self.steps().len()}
    }
    closed spec fn plan(&self)->Option<Seq<bool>> {Some(self.steps())}
    closed spec fn events(&self)->Seq<Option<bool>> {self.answered@}
    fn next(&mut self)->(r:Option<bool>){self.read()}
}
}
