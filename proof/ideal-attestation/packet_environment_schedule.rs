// Ghost extension staged in the original query_driver module. The checker adds
// its postconditions to the original scheduler without replacing executable code.
verus! {
pub struct Snapshot {
    epochs: Seq<Slot>, attempts: Seq<Slot>, boot: Phase, pub e: usize, pub c: usize,
}
pub open spec fn unique_lanes(q:Seq<Call>)->bool {
    forall|i:int,j:int| 0<=i<j<q.len() ==> #[trigger] q[i].channel!=#[trigger] q[j].channel
        || lane(q[i])!=lane(q[j])
}
impl Driver {
    pub closed spec fn snapshot(&self) -> Snapshot {
        Snapshot { epochs: self.epochs.slots@, attempts: self.attempts.slots@,
            boot: self.boot, e: self.e, c: self.c }
    }
}
impl Snapshot {
    pub closed spec fn epochs_limit(&self)->nat {self.e as nat}
    pub closed spec fn attempts_limit(&self)->nat {self.c as nat}
    pub closed spec fn empty(e:usize,c:usize) -> Self {
        Self { epochs: Seq::empty(), attempts: Seq::empty(), boot: Phase::Fresh, e,c }
    }
    spec fn fresh(id:usize) -> Slot { Slot { owner:id, cell:[Phase::Fresh,Phase::Fresh,Phase::Fresh,Phase::Fresh,Phase::Fresh] } }
    spec fn row(&self,ch:Input,id:usize) -> Slot {
        if client(ch) {self.attempts[id as int]} else {self.epochs[id as int]}
    }
    spec fn phase(&self,ch:Input,id:usize) -> Phase {
        if ch==Input::Start {self.boot} else {self.row(ch,id).cell[index(ch) as int]}
    }
    spec fn owner(&self,ch:Input,id:usize) -> usize {
        if client(ch) {self.attempts[id as int].owner} else {id}
    }
    spec fn present(&self,ch:Input,id:usize) -> bool {
        if ch==Input::Start {id==0} else if client(ch) {id<self.attempts.len()} else {id<self.epochs.len()}
    }
    spec fn permits(&self,ch:Input,id:usize) -> bool {
        self.present(ch,id) && self.phase(ch,id)==Phase::Fresh && match ch {
            Input::Start=>true, Input::Context=>self.boot==Phase::Open,
            Input::Prologue=>self.phase(Input::Context,id)==Phase::Open,
            Input::ResponderFlight=>self.phase(Input::Prologue,id)==Phase::Open,
            Input::ResponderReceive=>self.phase(Input::ResponderFlight,id)==Phase::Open,
            Input::ResponderSend=>self.phase(Input::ResponderReceive,id)==Phase::Pending,
            Input::InitiatorFirst=>self.phase(Input::Prologue,self.owner(ch,id))==Phase::Open,
            Input::InitiatorFinish=>self.phase(Input::InitiatorFirst,id)==Phase::Open,
            Input::InitiatorSend=>self.phase(Input::InitiatorFinish,id)==Phase::Open,
            Input::InitiatorReceive=>self.phase(Input::InitiatorSend,id)==Phase::Open,
        }
    }
    spec fn changed(row:Slot,j:nat,p:Phase) -> Slot {
        Slot {owner:row.owner, cell:vstd::array::spec_array_update(row.cell,j as int,p)}
    }
    spec fn mark(self,ch:Input,id:usize,p:Phase) -> Self {
        if ch==Input::Start { Self {boot:p,..self} }
        else {
            let next=Self::changed(self.row(ch,id),index(ch),p);
            if client(ch) {Self {attempts:self.attempts.update(id as int,next),..self}}
            else {Self {epochs:self.epochs.update(id as int,next),..self}}
        }
    }
    pub closed spec fn eval(self,cmd:Command) -> (Self,Action) {
        match cmd {
            Command::Epoch => if self.epochs.len()<self.e {
                let n=self.epochs.len() as usize;
                (Self {epochs:self.epochs.push(Self::fresh(n)),..self},Action::Enrolled(n))
            } else {(self,Action::Refused)},
            Command::Attempt(e) => if e<self.epochs.len() && self.attempts.len()<self.c {
                let n=self.attempts.len() as usize;
                (Self {attempts:self.attempts.push(Self::fresh(e)),..self},Action::Enrolled(n))
            } else {(self,Action::Refused)},
            Command::Ask(ch,id) => if self.permits(ch,id) {
                let call=Call {channel:ch,context:self.owner(ch,id),session:if client(ch) {id} else {0}};
                (self.mark(ch,id,Phase::Pending),Action::Forward(call))
            } else {(self,Action::Refused)},
            Command::Feedback(ch,id,f) => if self.present(ch,id) && self.phase(ch,id)==Phase::Pending
                && match f {Feedback::Leaked=>ch==Input::ResponderFlight,Feedback::Output=>ch!=Input::ResponderReceive,
                    Feedback::Abandon=>true} {
                (self.mark(ch,id,if f==Feedback::Output {Phase::Open} else {Phase::Closed}),Action::Recorded)
            } else {(self,Action::Refused)},
        }
    }

    spec fn count(&self,ch:Input)->nat {
        if ch==Input::Start {if self.boot==Phase::Fresh {0} else {1}}
        else if client(ch) {used(self.attempts,index(ch) as usize)} else {used(self.epochs,index(ch) as usize)}
    }
    pub closed spec fn accounts(&self,q:Seq<Call>)->bool {
        &&& unique_lanes(q)
        &&& forall|i:int| 0<=i<q.len() ==> {
            let call=#[trigger] q[i]; let id=lane(call);
            self.present(call.channel,id) && self.phase(call.channel,id)!=Phase::Fresh
        }
        &&& self.epochs.len()<=self.e && self.attempts.len()<=self.c
        &&& forall|i:int| 0<=i<self.attempts.len() ==> #[trigger] self.attempts[i].owner<self.epochs.len()
        &&& forall|ch:Input| #[trigger] calls(q,ch)==self.count(ch)
        &&& forall|i:int| 0<=i<q.len() ==> #[trigger] fits(q[i],self.e as nat,self.c as nat)
    }
    pub proof fn initial(e:usize,c:usize)
        ensures Snapshot::empty(e,c).accounts(Seq::empty()),
            Snapshot::empty(e,c).epochs_limit()==e,Snapshot::empty(e,c).attempts_limit()==c,
    {}
    pub proof fn limits(&self,q:Seq<Call>,k:nat)
        requires self.accounts(q),q.len()<=k,
        ensures forall|ch:Input| #[trigger] calls(q,ch)<=cap(ch,self.epochs_limit(),self.attempts_limit()) && calls(q,ch)<=k,
            traffic_count(q)<=4*client_cap(self.epochs_limit(),self.attempts_limit())+3*self.epochs_limit(),traffic_count(q)<=k,
            unique_lanes(q),q.len()<=1+4*client_cap(self.epochs_limit(),self.attempts_limit())+5*self.epochs_limit(),
            forall|i:int| 0<=i<q.len() ==> #[trigger] fits(q[i],self.epochs_limit(),self.attempts_limit()),
    {
        if self.e==0 && self.attempts.len()>0 {assert(self.attempts[0].owner<self.epochs.len());}
        assert forall|ch:Input| #[trigger] calls(q,ch)<=cap(ch,self.e as nat,self.c as nat) by {
            if client(ch) {used_bound(self.attempts,index(ch) as usize);}
            else if ch!=Input::Start {used_bound(self.epochs,index(ch) as usize);}
        }
        resource_bound(q,self.e as nat,self.c as nat,k);
    }
    #[verifier::rlimit(20)]
    pub proof fn next(self,cmd:Command,q:Seq<Call>)
        requires self.accounts(q),
        ensures ({
            let (s,a)=self.eval(cmd);
            &&& s.epochs_limit()==self.epochs_limit() && s.attempts_limit()==self.attempts_limit()
            &&& s.accounts(if let Action::Forward(call)=a {q.push(call)} else {q})
        }),
    {
        let (s,a)=self.eval(cmd);
        let next=if let Action::Forward(call)=a {q.push(call)} else {q};
        if let Action::Forward(call)=a {
            let id=lane(call);
            assert(self.present(call.channel,id));
            if client(call.channel) {assert(self.attempts[id as int].owner<self.epochs.len());}
            assert(fits(call,self.e as nat,self.c as nat));
        }
        assert forall|i:int| 0<=i<next.len() implies {
            let call=#[trigger] next[i]; let id=lane(call);
            s.present(call.channel,id) && s.phase(call.channel,id)!=Phase::Fresh
        } by {
            if i<q.len() {
                let call=q[i];let id=lane(call);assert(self.present(call.channel,id) && self.phase(call.channel,id)!=Phase::Fresh);
            }
        }
        assert forall|i:int,j:int| 0<=i<j<next.len() implies #[trigger] next[i].channel!=#[trigger] next[j].channel
            || lane(next[i])!=lane(next[j]) by {
            if j==q.len() {
                let code=next[i].channel;let id=lane(next[i]);
                assert(self.present(code,id) && self.phase(code,id)!=Phase::Fresh);
            } else {assert(q[i].channel!=q[j].channel || lane(q[i])!=lane(q[j]));}
        }
        assert forall|i:int| 0<=i<s.attempts.len() implies #[trigger] s.attempts[i].owner<s.epochs.len() by {
            if i<self.attempts.len() {assert(self.attempts[i].owner<self.epochs.len());}
        }
        assert forall|x:Input| #[trigger] calls(next,x)==s.count(x) by {
            let j=index(x) as usize;
            match cmd {
                Command::Epoch=>{append_used(self.epochs,Self::fresh(self.epochs.len() as usize),j);}
                Command::Attempt(e)=>{append_used(self.attempts,Self::fresh(e),j);}
                Command::Ask(ch,id) | Command::Feedback(ch,id,_)=>{
                    if matches!(a,Action::Forward(_)|Action::Recorded) {
                        if let Action::Forward(call)=a {extend_calls(q,call,x);}
                        if ch!=Input::Start {
                            let p=s.phase(ch,id);
                            let row=Self::changed(self.row(ch,id),index(ch),p);
                            if client(ch) {update_used(self.attempts,id as int,row,j);}
                            else {update_used(self.epochs,id as int,row,j);}
                            assert(row.cell[j as int]==if j==index(ch) {p} else {self.row(ch,id).cell[j as int]});
                            if client(ch)==client(x) && x!=Input::Start {assert((x==ch)==(index(x)==index(ch)));}
                        }
                    }
                }
            }
        }
    }
}
}
