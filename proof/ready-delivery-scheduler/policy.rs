verus! {
/// A pair is formed only after both stores. After its first delivery, finish the pair.
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum ReadyAction { Wait, Serve(usize), Send(usize), Pair(usize,usize) }

#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub struct ReadyHeads {
    pub released:usize, pub stored:usize, pub delivered:usize,
    pub active:bool, pub owed:Option<usize>,
}

impl ReadyHeads {
    pub open spec fn empty() -> Self {
        Self {released:0,stored:0,delivered:0,active:false,owed:None}
    }
    pub open spec fn valid(self) -> bool {
        &&& self.delivered<=self.stored<=self.released
        &&& self.active ==> self.stored<self.released
        &&& self.stored-self.delivered+(if self.active {1int} else {0int})<=2
        &&& self.owed matches Some(j) ==> !self.active && self.stored>=2 &&
            self.delivered+1==self.stored && (j+1==self.stored || j+2==self.stored)
    }
    pub open spec fn rank(self) -> int {
        3*self.released-2*self.stored-self.delivered-(if self.active {1int} else {0int})
    }
    pub open spec fn ready(self,i:int) -> bool {
        match self.owed {Some(j)=>i==j, None=>self.delivered<=i<self.stored}
    }
    pub open spec fn shape(self) -> ReadyAction {
        if let Some(j)=self.owed {ReadyAction::Send(j)}
        else if !self.active && self.stored<self.released && self.stored-self.delivered<2 {
            ReadyAction::Serve(self.stored)
        } else if self.stored-self.delivered==2 {
            ReadyAction::Pair(self.delivered,(self.delivered+1) as usize)
        } else if self.delivered<self.stored {ReadyAction::Send(self.delivered)}
        else {ReadyAction::Wait}
    }
    fn action(&self) -> (v:ReadyAction)
        requires self.valid(), ensures v==self.shape(),
    {
        if let Some(j)=self.owed {ReadyAction::Send(j)}
        else if !self.active && self.stored<self.released && self.stored-self.delivered<2 {
            ReadyAction::Serve(self.stored)
        } else if self.stored-self.delivered==2 {
            ReadyAction::Pair(self.delivered,self.delivered+1)
        } else if self.delivered<self.stored {ReadyAction::Send(self.delivered)}
        else {ReadyAction::Wait}
    }

    pub open spec fn after_delivery(self,i:usize) -> Self {
        let d=self.delivered;
        let owed=if self.stored-d==2 {Some(if i==d {(d+1) as usize} else {d})} else {None};
        Self {delivered:(d+1) as usize,owed,..self}
    }

    /// The replay accepts either actually ready member of a pair. Selection of a member
    /// by the live policy is separately constrained by the recorded public owners.
    pub open spec fn accept(self,e:Mark) -> Option<Self> {
        match e {
            Mark::Release(i,_) if i==self.released && i<usize::MAX => Some(Self{released:(i+1) as usize,..self}),
            Mark::Select(i) if self.shape()==ReadyAction::Serve(i) => Some(Self{active:true,..self}),
            Mark::Store(i) if self.active && i==self.stored => Some(Self{stored:(i+1) as usize,active:false,..self}),
            Mark::Deliver(i) if self.shape()==ReadyAction::Send(i) ||
                (self.shape() matches ReadyAction::Pair(a,b) && (i==a || i==b)) => Some(self.after_delivery(i)),
            _=>None,
        }
    }

    pub proof fn step_laws(self,e:Mark)
        requires self.valid(),
        ensures self.accept(e) matches Some(h) ==> h.valid() &&
                h.rank()==self.rank()+(if e is Release {3int} else {-1int}),
            self.rank()>=0,
            self.shape()==ReadyAction::Wait <==> self.stored==self.delivered && (self.active || self.stored==self.released),
            self.shape() matches ReadyAction::Pair(a,b) ==> a!=b && self.ready(a as int) && self.ready(b as int),
            self.shape() matches ReadyAction::Send(i) ==> self.ready(i as int),
            self.owed matches Some(i) ==> self.shape()==ReadyAction::Send(i),
    {
        match e {Mark::Release(_,_)|Mark::Select(_)|Mark::Store(_)|Mark::Deliver(_)=>{}}
    }

    fn send(&self,i:usize) -> (h:Self)
        requires self.valid(),self.delivered<self.stored,
        ensures h==self.after_delivery(i),
    {
        let d=self.delivered;
        let owed=if self.stored-d==2 {Some(if i==d {d+1} else {d})} else {None};
        Self{delivered:d+1,owed,..*self}
    }

    fn follow(&self,e:Mark) -> (h:Option<Self>)
        requires self.valid(), ensures h==self.accept(e),
    {
        match e {
            Mark::Release(i,_) if i==self.released && i<usize::MAX => Some(Self{released:i+1,..*self}),
            Mark::Store(i) if self.active && i==self.stored => Some(Self{stored:i+1,active:false,..*self}),
            Mark::Select(i) => {
                if let ReadyAction::Serve(j)=self.action() {
                    if i==j {return Some(Self{active:true,..*self});}
                }
                None
            }
            Mark::Deliver(i) => {
                match self.action() {
                    ReadyAction::Send(j) if i==j => Some(self.send(i)),
                    ReadyAction::Pair(a,b) if i==a || i==b => Some(self.send(i)),
                    _=>None,
                }
            }
            _=>None,
        }
    }
}

pub open spec fn ready_fold(t:Seq<Mark>) -> Option<ReadyHeads>
    decreases t.len(),
{
    if t.len()==0 {Some(ReadyHeads::empty())}
    else {match ready_fold(t.drop_last()) {Some(h)=>h.accept(t.last()),None=>None}}
}

pub open spec fn recorded_owner(t:Seq<Mark>,i:usize) -> Option<Owner>
    decreases t.len(),
{
    if t.len()==0 {None} else {match t.last() {
        Mark::Release(j,who) if j==i => Some(who),
        _=>recorded_owner(t.drop_last(),i),
    }}
}

pub proof fn ready_append(t:Seq<Mark>,e:Mark)
    ensures ready_fold(t.push(e))==match ready_fold(t) {Some(h)=>h.accept(e),None=>None},
{assert(t.push(e).drop_last() =~= t);}

pub proof fn owner_append(t:Seq<Mark>,e:Mark,i:usize)
    ensures recorded_owner(t.push(e),i)==match e {
        Mark::Release(j,who) if j==i => Some(who), _=>recorded_owner(t,i),
    },
{assert(t.push(e).drop_last() =~= t);}

pub open spec fn owner_before(a:Owner,b:Owner) -> bool {
    match (a,b) {
        (Owner::Control,_)=>true,(_,Owner::Control)=>false,
        (Owner::Client(i),Owner::Client(j))|(Owner::Server(i),Owner::Server(j))=>i<=j,
        (Owner::Client(_),Owner::Server(_))=>true,_=>false,
    }
}
fn prefer_old(a:Owner,b:Owner) -> (yes:bool)
    ensures yes==owner_before(a,b),
{
    match (a,b) {
        (Owner::Control,_)=>true,(_,Owner::Control)=>false,
        (Owner::Client(i),Owner::Client(j))|(Owner::Server(i),Owner::Server(j))=>i<=j,
        (Owner::Client(_),Owner::Server(_))=>true,_=>false,
    }
}

pub open spec fn pick(h:ReadyHeads,t:Seq<Mark>) -> Choice {
    match h.shape() {
        ReadyAction::Wait=>Choice::Wait, ReadyAction::Serve(i)=>Choice::Serve(i),
        ReadyAction::Send(i)=>Choice::Deliver(i),
        ReadyAction::Pair(a,b)=>match (recorded_owner(t,a),recorded_owner(t,b)) {
            (Some(x),Some(y))=>Choice::Deliver(if owner_before(x,y) {a} else {b}), _=>Choice::Wait,
        },
    }
}

fn owner_from_marks(t:&[Mark],id:usize) -> (v:Option<Owner>)
    ensures v==recorded_owner(t@,id),
{
    let mut v=None;
    let mut i=0;
    while i<t.len()
        invariant i<=t.len(), v==recorded_owner(t@.take(i as int),id),
        decreases t.len()-i,
    {
        if let Mark::Release(j,who)=t[i] {if j==id {v=Some(who);}}
        proof {
            owner_append(t@.take(i as int),t@[i as int],id);
            assert(t@.take(i as int+1) =~= t@.take(i as int).push(t@[i as int]));
        }
        i+=1;
    }
    assert(t@.take(i as int) =~= t@);
    v
}

pub struct ReadyPriority;
impl Selector for ReadyPriority {
    open spec fn decision(seed:u64,t:Seq<Mark>) -> Choice {
        match ready_fold(t) {Some(h)=>pick(h,t),None=>Choice::Wait}
    }
    fn select(_seed:u64,t:&[Mark]) -> (out:Choice) {
        let mut h=ReadyHeads {released:0,stored:0,delivered:0,active:false,owed:None};
        let mut i=0;
        while i<t.len()
            invariant i<=t.len(),h.valid(),ready_fold(t@.take(i as int))==Some(h),
            decreases t.len()-i,
        {
            let e=t[i];
            proof {
                ready_append(t@.take(i as int),e);
                assert(t@.take(i as int+1) =~= t@.take(i as int).push(e));
                h.step_laws(e);
            }
            if let Some(next)=h.follow(e) {h=next;} else {
                proof {rejected_suffix(t@,i as int+1);}
                return Choice::Wait;
            }
            i+=1;
        }
        assert(t@.take(i as int) =~= t@);
        match h.action() {
            ReadyAction::Wait=>Choice::Wait,ReadyAction::Serve(j)=>Choice::Serve(j),
            ReadyAction::Send(j)=>Choice::Deliver(j),
            ReadyAction::Pair(a,b)=>match (owner_from_marks(t,a),owner_from_marks(t,b)) {
                (Some(x),Some(y))=>Choice::Deliver(if prefer_old(x,y) {a} else {b}),_=>Choice::Wait,
            },
        }
    }
}

proof fn rejected_suffix(t:Seq<Mark>,n:int)
    requires 0<=n<=t.len(),ready_fold(t.take(n)).is_none(),
    ensures ready_fold(t).is_none(),
    decreases t.len()-n,
{
    if n==t.len() {assert(t.take(n) =~= t);} else {
        assert(t.drop_last().take(n) =~= t.take(n));
        rejected_suffix(t.drop_last(),n);
    }
}
}
