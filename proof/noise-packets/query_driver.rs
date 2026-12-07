//! Public single-use scheduling of the replicated NK packet experiment.
use vstd::prelude::*;

verus! {
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Input { Start, Context, Prologue, ResponderFlight, ResponderReceive, ResponderSend,
                InitiatorFirst, InitiatorFinish, InitiatorSend, InitiatorReceive }
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Feedback { Output, Leaked, Abandon }
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Command { Epoch, Attempt(usize), Ask(Input,usize), Feedback(Input,usize,Feedback) }
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub struct Call {pub channel:Input,pub context:usize,pub session:usize}
#[derive(Clone,Copy,PartialEq,Eq,Debug)]
pub enum Action { Refused, Enrolled(usize), Recorded, Forward(Call) }

pub open spec fn client(c:Input)->bool {
    matches!(c,Input::InitiatorFirst|Input::InitiatorFinish|Input::InitiatorSend|Input::InitiatorReceive)
}
pub open spec fn index(c:Input)->nat {
    match c {Input::Context|Input::InitiatorFirst|Input::Start=>0,Input::Prologue|Input::InitiatorFinish=>1,
        Input::ResponderFlight|Input::InitiatorSend=>2,Input::ResponderReceive|Input::InitiatorReceive=>3,
        Input::ResponderSend=>4}
}
fn coord(c:Input)->(p:(bool,usize))
    ensures p.0==client(c),p.1==index(c),p.1<5,
{
    match c {Input::Start|Input::Context=>(false,0),Input::Prologue=>(false,1),
        Input::ResponderFlight=>(false,2),Input::ResponderReceive=>(false,3),Input::ResponderSend=>(false,4),
        Input::InitiatorFirst=>(true,0),Input::InitiatorFinish=>(true,1),Input::InitiatorSend=>(true,2),Input::InitiatorReceive=>(true,3)}
}
pub open spec fn traffic(c:Input)->bool { !matches!(c,Input::Start|Input::Context|Input::Prologue) }

#[derive(Clone,Copy,PartialEq,Eq)]
enum Phase { Fresh, Pending, Open, Closed }
#[derive(Clone,Copy)]
struct Slot {owner:usize, cell:[Phase;5]}
struct Book {slots:Vec<Slot>,log:Ghost<Seq<usize>>}

pub open spec fn tally(log:Seq<usize>,c:usize)->nat decreases log.len() {
    if log.len()==0 {0} else {tally(log.drop_last(),c)+if log.last()==c {1nat} else {0}}
}
spec fn used(xs:Seq<Slot>,j:usize)->nat decreases xs.len() {
    if xs.len()==0 {0} else {used(xs.drop_last(),j)+if xs.last().cell[j as int]==Phase::Fresh {0nat} else {1}}
}
proof fn append_tally(log:Seq<usize>,x:usize,j:usize)
    ensures tally(log.push(x),j)==tally(log,j)+if x==j {1nat} else {0},
{assert(log.push(x).drop_last() =~= log);}
proof fn append_used(xs:Seq<Slot>,x:Slot,j:usize)
    requires j<5,
    ensures used(xs.push(x),j)==used(xs,j)+if x.cell[j as int]==Phase::Fresh {0nat} else {1},
{assert(xs.push(x).drop_last() =~= xs);}
proof fn update_used(xs:Seq<Slot>,row:int,new:Slot,j:usize)
    requires 0<=row<xs.len(),j<5,
    ensures used(xs.update(row,new),j)+(if xs[row].cell[j as int]==Phase::Fresh {0nat} else {1})
        ==used(xs,j)+(if new.cell[j as int]==Phase::Fresh {0nat} else {1}),
    decreases xs.len(),
{
    if row==xs.len()-1 {assert(xs.update(row,new).drop_last() =~= xs.drop_last());}
    else {
        update_used(xs.drop_last(),row,new,j);
        assert(xs.update(row,new).drop_last() =~= xs.drop_last().update(row,new));
    }
}
proof fn used_bound(xs:Seq<Slot>,j:usize)
    requires j<5,
    ensures used(xs,j)<=xs.len(),
    decreases xs.len(),
{if xs.len()>0 {used_bound(xs.drop_last(),j);}}

impl Book {
    spec fn ok(&self)->bool {forall|j:usize| j<5 ==> #[trigger] tally(self.log@,j)==used(self.slots@,j)}
    fn empty()->(b:Self) ensures b.ok(),b.slots@.len()==0,b.log@.len()==0,
    {Book{slots:Vec::new(),log:Ghost(Seq::empty())}}
    fn insert(&mut self,owner:usize)
        requires old(self).ok(),old(self).slots.len()<usize::MAX,
        ensures final(self).ok(),final(self).log==old(self).log,
            final(self).slots@==old(self).slots@.push(final(self).slots@.last()),
            final(self).slots@.last().owner==owner,
            forall|j:int| 0<=j<5 ==> #[trigger] final(self).slots@.last().cell[j]==Phase::Fresh,
    {
        let s=Slot{owner,cell:[Phase::Fresh;5]};self.slots.push(s);
        proof {assert forall|j:usize| j<5 implies #[trigger] tally(self.log@,j)==used(self.slots@,j) by {
            append_used(old(self).slots@,s,j);
        }}
    }
    fn change(&mut self,id:usize,j:usize,phase:Phase)
        requires old(self).ok(),id<old(self).slots.len(),j<5,!matches!(phase,Phase::Fresh),
            (matches!(phase,Phase::Pending))==(old(self).slots@[id as int].cell[j as int]==Phase::Fresh),
        ensures final(self).ok(),
            final(self).slots@==old(self).slots@.update(id as int,final(self).slots@[id as int]),
            final(self).slots@[id as int].owner==old(self).slots@[id as int].owner,
            final(self).slots@[id as int].cell@==old(self).slots@[id as int].cell@.update(j as int,phase),
            final(self).log@==if matches!(phase,Phase::Pending) {old(self).log@.push(j)} else {old(self).log@},
    {
        let mut row=self.slots[id];row.cell[j]=phase;self.slots.set(id,row);
        if matches!(phase,Phase::Pending) {self.log=Ghost(self.log@.push(j));}
        proof {assert forall|x:usize| x<5 implies #[trigger] tally(self.log@,x)==used(self.slots@,x) by {
            update_used(old(self).slots@,id as int,row,x);append_tally(old(self).log@,j,x);
        }}
    }
}
pub struct Driver {epochs:Book,attempts:Book,boot:Phase,e:usize,c:usize}
impl Driver {
    pub closed spec fn valid(&self)->bool {
        self.epochs.ok() && self.attempts.ok() && self.epochs.slots.len()<=self.e && self.attempts.slots.len()<=self.c
        && forall|i:int| 0<=i<self.attempts.slots.len() ==> #[trigger] self.attempts.slots@[i].owner<self.epochs.slots.len()
    }
    pub closed spec fn epochs(&self)->nat {self.epochs.slots@.len()}
    pub closed spec fn attempts(&self)->nat {self.attempts.slots@.len()}
    pub closed spec fn epoch_limit(&self)->nat {self.e as nat}
    pub closed spec fn attempt_limit(&self)->nat {self.c as nat}
    pub closed spec fn queries(&self,ch:Input)->nat {
        if matches!(ch,Input::Start) {if matches!(self.boot,Phase::Fresh) {0} else {1}}
        else if client(ch) {tally(self.attempts.log@,index(ch) as usize)}
        else {tally(self.epochs.log@,index(ch) as usize)}
    }
    pub fn new(e:usize,c:usize)->(s:Self)
        ensures s.valid(),s.epochs()==0,s.attempts()==0,s.epoch_limit()==e,s.attempt_limit()==c,
            forall|ch:Input| #[trigger] s.queries(ch)==0,
    {Driver{epochs:Book::empty(),attempts:Book::empty(),boot:Phase::Fresh,e,c}}

    pub proof fn channel_cap(&self,ch:Input)
        requires self.valid(),
        ensures self.queries(ch)<=cap(ch,self.epoch_limit(),self.attempt_limit()),
    {
        let j=index(ch) as usize;
        if client(ch) {
            used_bound(self.attempts.slots@,j);
            if self.e==0 && self.attempts.slots.len()>0 {assert(self.attempts.slots@[0].owner<self.epochs.slots.len());}
        } else if !matches!(ch,Input::Start) {used_bound(self.epochs.slots@,j);}
    }
    pub closed spec fn intact(&self,previous:&Self)->bool {
        self.e==previous.e && self.c==previous.c
    }

    // A submitted input remains spent after success, failure, abandonment,
    // malformed feedback, other lanes' operations, or later registrations.
    pub closed spec fn spent(&self,ch:Input,id:usize)->bool {
        self.present(ch,id) && self.phase(ch,id)!=Phase::Fresh
    }
    pub open spec fn retains(&self,previous:&Self)->bool {
        forall|ch:Input,id:usize| #[trigger] previous.spent(ch,id) ==> self.spent(ch,id)
    }
    fn enroll(&mut self,epoch:Option<usize>)->(a:Action)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).intact(old(self)),final(self).retains(old(self)),
            forall|ch:Input| #[trigger] final(self).queries(ch)==old(self).queries(ch),
            match epoch {
                None=>(a==Action::Enrolled(old(self).epochs() as usize))==(old(self).epochs()<old(self).epoch_limit()),
                Some(e)=>(a==Action::Enrolled(old(self).attempts() as usize))==(e<old(self).epochs() && old(self).attempts()<old(self).attempt_limit())
            }, !(a is Forward),
    {
        match epoch {
            None=>{
                let n=self.epochs.slots.len();if n>=self.e {return Action::Refused;}
                self.epochs.insert(n);Action::Enrolled(n)
            }
            Some(e)=>{
                let n=self.attempts.slots.len();
                if e>=self.epochs.slots.len() || n>=self.c {return Action::Refused;}
                self.attempts.insert(e);Action::Enrolled(n)
            }
        }
    }

    spec fn present(&self,ch:Input,id:usize)->bool {
        if matches!(ch,Input::Start) {id==0}
        else if client(ch) {id<self.attempts()} else {id<self.epochs()}
    }
    closed spec fn phase(&self,ch:Input,id:usize)->Phase {
        if matches!(ch,Input::Start) {self.boot} else if client(ch) {self.attempts.slots@[id as int].cell[index(ch) as int]}
        else {self.epochs.slots@[id as int].cell[index(ch) as int]}
    }
    spec fn ctx(&self,ch:Input,id:usize)->usize {
        if client(ch) {self.attempts.slots@[id as int].owner} else {id}
    }
    pub closed spec fn permitted(&self,ch:Input,id:usize)->bool {
        self.present(ch,id) && self.phase(ch,id)==Phase::Fresh && match ch {
            Input::Start=>true,Input::Context=>matches!(self.boot,Phase::Open),
            Input::Prologue=>self.phase(Input::Context,id)==Phase::Open,
            Input::ResponderFlight=>self.phase(Input::Prologue,id)==Phase::Open,
            Input::ResponderReceive=>self.phase(Input::ResponderFlight,id)==Phase::Open,
            Input::ResponderSend=>self.phase(Input::ResponderReceive,id)==Phase::Pending,
            Input::InitiatorFirst=>self.phase(Input::Prologue,self.ctx(ch,id))==Phase::Open,
            Input::InitiatorFinish=>self.phase(Input::InitiatorFirst,id)==Phase::Open,
            Input::InitiatorSend=>self.phase(Input::InitiatorFinish,id)==Phase::Open,
            Input::InitiatorReceive=>self.phase(Input::InitiatorSend,id)==Phase::Open,
        }
    }
    fn allowed(&self,ch:Input,id:usize)->(b:bool)
        requires self.valid(),
        ensures b==self.permitted(ch,id),
    {
        if matches!(ch,Input::Start) {return id==0 && matches!(self.boot,Phase::Fresh);}
        let (init,j)=coord(ch);
        let row=if init {
            if id>=self.attempts.slots.len(){return false;}self.attempts.slots[id]
        } else {
            if id>=self.epochs.slots.len(){return false;}self.epochs.slots[id]
        };
        if !matches!(row.cell[j],Phase::Fresh) {return false;}
        match ch {
            Input::Start=>false,Input::Context=>matches!(self.boot,Phase::Open),
            Input::Prologue=>matches!(row.cell[0],Phase::Open),Input::ResponderFlight=>matches!(row.cell[1],Phase::Open),
            Input::ResponderReceive=>matches!(row.cell[2],Phase::Open),Input::ResponderSend=>matches!(row.cell[3],Phase::Pending),
            Input::InitiatorFirst=>matches!(self.epochs.slots[row.owner].cell[1],Phase::Open),
            Input::InitiatorFinish=>matches!(row.cell[0],Phase::Open),Input::InitiatorSend=>matches!(row.cell[1],Phase::Open),
            Input::InitiatorReceive=>matches!(row.cell[2],Phase::Open),
        }
    }
    pub closed spec fn label(&self,ch:Input,id:usize)->Call {
        Call{channel:ch,context:self.ctx(ch,id),session:if client(ch) {id} else {0}}
    }
    fn ask(&mut self,ch:Input,id:usize)->(a:Action)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).intact(old(self)),final(self).retains(old(self)),
            a==if old(self).permitted(ch,id) {Action::Forward(old(self).label(ch,id))} else {Action::Refused},
            forall|x:Input| #[trigger] final(self).queries(x)==old(self).queries(x)
                +(if a is Forward && x==ch {1nat} else {0}),
            if a is Forward {final(self).phase(ch,id)==Phase::Pending && final(self).spent(ch,id) && !old(self).spent(ch,id)}
            else {*final(self)==*old(self)},
    {
        if !self.allowed(ch,id) {return Action::Refused;}
        let (init,j)=coord(ch);
        let ctx=if init {self.attempts.slots[id].owner} else {id};
        if matches!(ch,Input::Start) {self.boot=Phase::Pending;}
        else if init {self.attempts.change(id,j,Phase::Pending);}
        else {self.epochs.change(id,j,Phase::Pending);}
        proof {assert forall|x:Input| #[trigger] self.queries(x)==old(self).queries(x)+(if x==ch {1nat} else {0}) by {
            let k=index(x) as usize;
            if !matches!(ch,Input::Start) && client(x)==init && x!=Input::Start {
                if init {append_tally(old(self).attempts.log@,j,k);} else {append_tally(old(self).epochs.log@,j,k);}
                assert((index(x)==index(ch))==(x==ch));
            }
        }}
        Action::Forward(Call{channel:ch,context:ctx,session:if init {id} else {0}})
    }

    pub closed spec fn accepts_feedback(&self,ch:Input,id:usize,f:Feedback)->bool {
        self.present(ch,id) && self.phase(ch,id)==Phase::Pending && match f {
            Feedback::Output=>!matches!(ch,Input::ResponderReceive),
            Feedback::Leaked=>matches!(ch,Input::ResponderFlight),
            Feedback::Abandon=>true
        }
    }
    pub proof fn responder_has_no_ack(&self,id:usize)
        ensures !self.accepts_feedback(Input::ResponderReceive,id,Feedback::Output),
    {}

    fn feedback(&mut self,ch:Input,id:usize,f:Feedback)->(a:Action)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).intact(old(self)),final(self).retains(old(self)),
            a==if old(self).accepts_feedback(ch,id,f) {Action::Recorded} else {Action::Refused},
            forall|x:Input| #[trigger] final(self).queries(x)==old(self).queries(x),
    {
        let (init,j)=coord(ch);
        let current=if matches!(ch,Input::Start) {if id!=0 {return Action::Refused;}self.boot}
            else if init {if id>=self.attempts.slots.len(){return Action::Refused;}self.attempts.slots[id].cell[j]}
            else {if id>=self.epochs.slots.len(){return Action::Refused;}self.epochs.slots[id].cell[j]};
        if !matches!(current,Phase::Pending) || (matches!(f,Feedback::Output) && matches!(ch,Input::ResponderReceive))
            || (matches!(f,Feedback::Leaked) && !matches!(ch,Input::ResponderFlight)) {return Action::Refused;}
        let p=if matches!(f,Feedback::Output) {Phase::Open} else {Phase::Closed};
        if matches!(ch,Input::Start) {self.boot=p;}
        else if init {self.attempts.change(id,j,p);}
        else {self.epochs.change(id,j,p);}
        Action::Recorded
    }

    proof fn admissible_label(&self,ch:Input,id:usize)
        requires self.valid(),self.permitted(ch,id),
        ensures lane(self.label(ch,id))==id, fits(self.label(ch,id),self.epoch_limit(),self.attempt_limit()),
    {
        if client(ch) {assert(self.attempts.slots@[id as int].owner<self.epochs.slots.len());}
    }

    pub fn step(&mut self, cmd:Command)->(result:Action)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).intact(old(self)),final(self).retains(old(self)),
            final(self).attempt_limit()==old(self).attempt_limit(), final(self).epoch_limit()==old(self).epoch_limit(),
            if let Action::Forward(call)=result {
                cmd == Command::Ask(call.channel,lane(call))
            } else {true},
            forall|x:Input| #[trigger] final(self).queries(x)==old(self).queries(x)
                +(if let Action::Forward(call)=result {if call.channel==x {1nat} else {0}} else {0}),
            if let Action::Forward(call)=result {
                let id=lane(call);
                &&& !old(self).spent(call.channel,id) && final(self).spent(call.channel,id)
                &&& fits(call,old(self).epoch_limit(),old(self).attempt_limit())
            } else {true},
            match cmd {
                Command::Ask(ch,id)=>result==if old(self).permitted(ch,id) {Action::Forward(old(self).label(ch,id))} else {Action::Refused},
                Command::Feedback(ch,id,f)=>result==if old(self).accepts_feedback(ch,id,f) {Action::Recorded} else {Action::Refused},
                _=>!(result is Forward)
            },
    {
        match cmd {Command::Epoch=>self.enroll(None),Command::Attempt(e)=>self.enroll(Some(e)),
            Command::Ask(ch,id)=>{
                proof {if self.permitted(ch,id){self.admissible_label(ch,id);}}
                self.ask(ch,id)
            },Command::Feedback(ch,id,f)=>self.feedback(ch,id,f)}
    }
}

// Each app branch is independently replicated. No second application slot is used.
impl Call {
    pub fn message_slot(&self)->(n:usize) ensures n==0, {0}
}

// Indices are in outer-to-inner replication order and use CryptoVerif's 1..N
// convention. Converting to u128 before adding one also covers usize::MAX.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Address {
    Root,
    Context(u128),
    Session(u128, u128),
    Message(u128, u128, u128),
}

impl Input {
    pub fn port_name(self) -> &'static str {
        match self {
            Input::Start => "c_start",
            Input::Context => "c_new_context",
            Input::Prologue => "c_public_prologue",
            Input::InitiatorFirst => "c_config_initiator",
            Input::InitiatorFinish => "c_resp2init_recv",
            Input::InitiatorSend => "c_N_init_send_config",
            Input::InitiatorReceive => "c_N_init_recv",
            Input::ResponderFlight => "c_init2resp_recv",
            Input::ResponderReceive => "c_N_resp_recv",
            Input::ResponderSend => "c_N_resp_send_config",
        }
    }
}

impl Call {
    pub fn address(&self) -> (address: Address)
        ensures match address {
            Address::Root => self.channel == Input::Start,
            Address::Context(i) => matches!(self.channel, Input::Context | Input::Prologue)
                && i == self.context + 1,
            Address::Session(i, j) => matches!(self.channel,
                Input::InitiatorFirst | Input::InitiatorFinish | Input::ResponderFlight)
                && i == self.context + 1 && j == self.session + 1,
            Address::Message(i, j, k) => matches!(self.channel,
                Input::InitiatorSend | Input::InitiatorReceive |
                Input::ResponderReceive | Input::ResponderSend)
                && i == self.context + 1 && j == self.session + 1 && k == 1,
        },
    {
        let context = self.context as u128 + 1;
        let session = self.session as u128 + 1;
        match self.channel {
            Input::Start => Address::Root,
            Input::Context | Input::Prologue => Address::Context(context),
            Input::InitiatorFirst | Input::InitiatorFinish | Input::ResponderFlight =>
                Address::Session(context, session),
            _ => Address::Message(context, session, self.message_slot() as u128 + 1),
        }
    }
}

// The port's contract describes one attempted submission, including a submission
// with no eventual output. It does not give the driver an authentication result.
pub trait GamePort {
    spec fn submissions(&self)->Seq<Call>;
    fn submit(&mut self,call:Call)
        ensures final(self).submissions()==old(self).submissions().push(call);
}
pub fn dispatch<P: GamePort>(d:&mut Driver,cmd:Command,p:&mut P)->(a:Action)
    requires old(d).valid(),
    ensures final(d).valid(),final(d).intact(old(d)),final(d).retains(old(d)),
        final(p).submissions()==if let Action::Forward(call)=a {old(p).submissions().push(call)} else {old(p).submissions()},
        if let Action::Forward(call)=a {
            let id=lane(call);
            &&& !old(d).spent(call.channel,id) && final(d).spent(call.channel,id)
            &&& fits(call,old(d).epoch_limit(),old(d).attempt_limit())
        } else {true},
        forall|ch:Input| #[trigger] final(d).queries(ch)==old(d).queries(ch)+
            if let Action::Forward(call)=a {if call.channel==ch {1nat} else {0}} else {0},
{
    let action=d.step(cmd);
    if let Action::Forward(call)=action {p.submit(call);}
    action
}
pub struct PublicQueue {pub calls:Vec<Call>}
impl GamePort for PublicQueue {
    open spec fn submissions(&self)->Seq<Call> {self.calls@}
    fn submit(&mut self,call:Call) {self.calls.push(call);}
}

pub open spec fn lane(call:Call)->usize {if client(call.channel) {call.session} else {call.context}}
pub open spec fn positive(n:nat)->nat {if n==0 {1} else {n}}
pub open spec fn client_cap(e:nat,c:nat)->nat {if e==0 {0} else {c}}
pub open spec fn fits(call:Call,e:nat,c:nat)->bool {
    let ch=call.channel;
    &&& ch!=Input::Start ==> call.context<e
    &&& client(ch) ==> call.session<client_cap(e,c)
    &&& !client(ch) ==> call.session==0
    &&& call.context<positive(e)
    &&& call.session<positive(client_cap(e,c))
}
pub open spec fn calls(xs:Seq<Call>,ch:Input)->nat decreases xs.len() {
    if xs.len()==0 {0} else {calls(xs.drop_last(),ch)+if xs.last().channel==ch {1nat} else {0}}
}
proof fn extend_calls(xs:Seq<Call>,call:Call,ch:Input)
    ensures calls(xs.push(call),ch)==calls(xs,ch)+if call.channel==ch {1nat} else {0},
{assert(xs.push(call).drop_last() =~= xs);}

impl Driver {
    // Fluid schedules may call step repeatedly after observing public outputs.
    // This same entry handles any finite recorded command sequence in order.
    pub fn collect(&mut self,commands:&[Command])->(out:Vec<Call>)
        requires old(self).valid(),
        ensures final(self).valid(),final(self).intact(old(self)),out.len()<=commands.len(),
            forall|ch:Input| #[trigger] calls(out@,ch)+old(self).queries(ch)==final(self).queries(ch),
            forall|ch:Input| #[trigger] calls(out@,ch)<=cap(ch,old(self).epoch_limit(),old(self).attempt_limit()),
            out@.no_duplicates(),
            forall|j:int| 0<=j<out.len() ==> #[trigger] fits(out@[j],old(self).epoch_limit(),old(self).attempt_limit()),
    {
        let mut queue = PublicQueue { calls: Vec::new() };
        let mut i = 0;
        while i<commands.len()
            invariant self.valid(),self.intact(old(self)),queue.calls.len()<=i<=commands.len(),
                forall|ch:Input| #[trigger] calls(queue.calls@,ch)+old(self).queries(ch)==self.queries(ch),
                queue.calls@.no_duplicates(),
                forall|j:int| 0<=j<queue.calls.len() ==> #[trigger] self.spent(queue.calls@[j].channel,lane(queue.calls@[j])),
                forall|j:int| 0<=j<queue.calls.len() ==> #[trigger] fits(queue.calls@[j],old(self).epoch_limit(),old(self).attempt_limit()),
            decreases commands.len()-i,
        {
            let ghost old_out=queue.calls@;let ghost before=*self;
            let action=dispatch(self, commands[i], &mut queue);
            if let Action::Forward(call)=action {
                proof {assert(!old_out.contains(call)) by {
                    if old_out.contains(call) {
                        let j=choose|j:int| 0<=j<old_out.len() && old_out[j]==call;
                        assert(before.spent(old_out[j].channel,lane(old_out[j])));
                    }
                }}
                proof {assert forall|ch:Input| #[trigger] calls(queue.calls@,ch)+old(self).queries(ch)==self.queries(ch) by {
                    extend_calls(old_out,call,ch);
                }}
            }
            proof {assert forall|j:int| 0<=j<queue.calls.len() implies #[trigger] self.spent(queue.calls@[j].channel,lane(queue.calls@[j])) by {
                if j<old_out.len() {assert(before.spent(old_out[j].channel,lane(old_out[j])));}
            }}
            i+=1;
        }
        proof {assert forall|ch:Input| #[trigger] calls(queue.calls@,ch)<=cap(ch,old(self).epoch_limit(),old(self).attempt_limit()) by {self.channel_cap(ch);}}
        queue.calls
    }
}

pub open spec fn traffic_count(xs:Seq<Call>)->nat decreases xs.len() {
    if xs.len()==0 {0} else {traffic_count(xs.drop_last()) + if traffic(xs.last().channel) {1nat} else {0}}
}
proof fn totals(xs:Seq<Call>)
    ensures traffic_count(xs)==calls(xs,Input::InitiatorFirst)+calls(xs,Input::InitiatorFinish)+calls(xs,Input::InitiatorSend)
        +calls(xs,Input::InitiatorReceive)+calls(xs,Input::ResponderFlight)+calls(xs,Input::ResponderReceive)+calls(xs,Input::ResponderSend),
        xs.len()==traffic_count(xs)+calls(xs,Input::Start)+calls(xs,Input::Context)+calls(xs,Input::Prologue),
    decreases xs.len(),
{
    if xs.len()>0 {
        totals(xs.drop_last());
        match xs.last().channel {Input::Start|Input::Context|Input::Prologue|Input::InitiatorFirst|Input::InitiatorFinish
                |Input::InitiatorReceive|Input::InitiatorSend|Input::ResponderFlight|Input::ResponderReceive|Input::ResponderSend=>{}}
    }
}
pub proof fn resource_bound(xs:Seq<Call>,e:nat,c:nat,steps:nat)
    requires forall|ch:Input| #[trigger] calls(xs,ch)<=cap(ch,e,c),xs.len()<=steps,
    ensures traffic_count(xs)<=4*client_cap(e,c)+3*e,traffic_count(xs)<=steps,
        xs.len()<=1+4*client_cap(e,c)+5*e,
        forall|ch:Input| #[trigger] calls(xs,ch)<=steps,
{
    totals(xs);
    let init=Input::InitiatorFirst;let finish=Input::InitiatorFinish;let send=Input::InitiatorSend;let recv=Input::InitiatorReceive;
    assert(calls(xs,init)<=client_cap(e,c) && calls(xs,finish)<=client_cap(e,c)
        && calls(xs,send)<=client_cap(e,c) && calls(xs,recv)<=client_cap(e,c));
    assert(calls(xs,Input::ResponderFlight)<=e && calls(xs,Input::ResponderReceive)<=e && calls(xs,Input::ResponderSend)<=e);
    assert(calls(xs,Input::Start)<=1 && calls(xs,Input::Context)<=e && calls(xs,Input::Prologue)<=e);
    assert forall|ch:Input| #[trigger] calls(xs,ch)<=steps by {
        match ch {Input::Start|Input::Context|Input::Prologue|Input::InitiatorFirst|Input::InitiatorFinish
                |Input::InitiatorReceive|Input::InitiatorSend|Input::ResponderFlight|Input::ResponderReceive|Input::ResponderSend=>{}}
    }
}

// A source adapter may process an arbitrary prefix of the public command
// history. The dispatch budget counts commands, including rejected ones.
pub fn bounded(e:usize,c:usize,budget:usize,commands:&[Command])->(out:Vec<Call>)
    ensures out.len()<=budget,out.len()<=commands.len(),out@.no_duplicates(),
        traffic_count(out@)<=4*client_cap(e as nat,c as nat)+3*e,
        out.len()<=1+4*client_cap(e as nat,c as nat)+5*e,
        forall|ch:Input| #[trigger] calls(out@,ch)<=cap(ch,e as nat,c as nat) && calls(out@,ch)<=budget,
        forall|j:int| 0<=j<out.len() ==> #[trigger] fits(out@[j],e as nat,c as nat),
{
    let mut d=Driver::new(e,c);
    let n=if budget<commands.len() {budget} else {commands.len()};
    let out=d.collect(&commands[..n]);
    proof {resource_bound(out@,e as nat,c as nat,n as nat);}
    out
}

pub open spec fn cap(ch:Input,e:nat,c:nat)->nat {
    if matches!(ch,Input::Start) {1} else if client(ch) {if e==0 {0} else {c}} else {e}
}
}
