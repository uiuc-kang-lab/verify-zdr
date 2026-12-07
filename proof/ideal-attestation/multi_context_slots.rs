// All earlier enrolled epoch slots and every attempt (including its owner and
// all phases) survive subsequent bootstrap commands byte-for-byte.
verus!{
pub closed spec fn multi_slots(a:Snapshot,b:Snapshot)->bool{
    a.e==b.e && a.c==b.c && a.epochs.len()<=b.epochs.len() && a.attempts==b.attempts &&
        forall|i:int|0<=i<a.epochs.len() ==> #[trigger]b.epochs[i]==a.epochs[i]
}
pub closed spec fn multi_new(a:Snapshot,id:usize)->bool{id>=a.epochs.len()}
pub closed spec fn multi_boot(a:Snapshot,b:Snapshot)->bool{a.boot==b.boot}
pub open spec fn multi_unboot(cmd:Command)->bool{
    match cmd{Command::Ask(Input::Start,_)|Command::Feedback(Input::Start,_,_)=>false,_=>true}
}
pub open spec fn multi_safe(a:Snapshot,cmd:Command)->bool{
    match cmd{
        Command::Epoch|Command::Ask(Input::Start,_)|Command::Feedback(Input::Start,_,_)=>true,
        Command::Ask(Input::Context,id)|Command::Ask(Input::Prologue,id)|
        Command::Feedback(Input::Context,id,_)|Command::Feedback(Input::Prologue,id,_)=>multi_new(a,id),
        _=>false
    }
}
pub proof fn multi_initial(a:Snapshot)
    ensures multi_slots(a,a),multi_boot(a,a),
{}
pub proof fn multi_transitive(a:Snapshot,b:Snapshot,c:Snapshot)
    ensures multi_slots(a,b) && multi_slots(b,c) ==> multi_slots(a,c),
        multi_boot(a,b) && multi_boot(b,c) ==> multi_boot(a,c),
{
    if multi_slots(a,b) && multi_slots(b,c){
        assert forall|i:int|0<=i<a.epochs.len() implies #[trigger]c.epochs[i]==a.epochs[i] by{assert(c.epochs[i]==b.epochs[i]);}
    }
}
pub proof fn multi_step(origin:Snapshot,s:Snapshot,cmd:Command)
    ensures ({
        let (t,action)=s.eval(cmd);
        &&& multi_slots(origin,s) && multi_safe(origin,cmd) ==> multi_slots(origin,t)
        &&& multi_slots(origin,s) && cmd==Command::Epoch && action is Enrolled ==> multi_new(origin,action->Enrolled_0)
        &&& multi_boot(origin,s) && multi_unboot(cmd) ==> multi_boot(origin,t)
    }),
{
    let (t,act)=s.eval(cmd);
    if multi_slots(origin,s) && multi_safe(origin,cmd){
        assert forall|i:int|0<=i<origin.epochs.len() implies #[trigger]t.epochs[i]==origin.epochs[i] by{
            assert(s.epochs[i]==origin.epochs[i]);
            match cmd{
                Command::Epoch=>{},
                Command::Ask(ch,id)|Command::Feedback(ch,id,_)=>{if ch!=Input::Start{assert(i!=id);}},
                _=>{}
            }
        }
    }
}
// The responder/initiator roles of any already-ready retained context can
// still run, with matching owner and attempt label, after further bootstrap.
pub proof fn multi_roles(a:Snapshot,b:Snapshot,id:usize,attempt:usize)
    requires multi_slots(a,b),a.eval(Command::Ask(Input::ResponderFlight,id)).1 is Forward,
        a.eval(Command::Attempt(id)).1==Action::Enrolled(attempt),
        a.eval(Command::Attempt(id)).0.eval(Command::Ask(Input::InitiatorFirst,attempt)).1 is Forward,
    ensures b.eval(Command::Ask(Input::ResponderFlight,id)).1==Action::Forward(Call{channel:Input::ResponderFlight,context:id,session:0}),
        b.eval(Command::Attempt(id)).1==Action::Enrolled(attempt),
        b.eval(Command::Attempt(id)).0.eval(Command::Ask(Input::InitiatorFirst,attempt)).1==
            Action::Forward(Call{channel:Input::InitiatorFirst,context:id,session:attempt}),
{
    assert(id<a.epochs.len());assert(b.epochs[id as int]==a.epochs[id as int]);assert(attempt==a.attempts.len());
    let next=b.eval(Command::Attempt(id)).0;assert(next.attempts[attempt as int]==Snapshot::fresh(id));
}
}
verus!{
pub closed spec fn multi_count(s:Snapshot)->nat{s.epochs.len()}
pub proof fn multi_counts(a:Snapshot,b:Snapshot,cmd:Command)
    ensures multi_slots(a,b) ==> multi_count(a)<=multi_count(b),
        multi_count(b)<=multi_count(b.eval(cmd).0),
        cmd==Command::Epoch && b.eval(cmd).1 is Enrolled ==> multi_count(b.eval(cmd).0)==multi_count(b)+1
            && b.eval(cmd).1==Action::Enrolled(multi_count(b) as usize)
            && multi_count(b.eval(cmd).0)==b.eval(cmd).1->Enrolled_0 as nat+1,
        multi_new(a,0usize) ==> multi_count(a)==0,
{}
pub proof fn multi_later(a:Snapshot,id:usize) ensures multi_new(a,id)==(multi_count(a)<=id),{}
pub open spec fn multi_eligible(s:Snapshot,id:usize)->bool{
    &&& s.eval(Command::Ask(Input::ResponderFlight,id)).1==Action::Forward(Call{channel:Input::ResponderFlight,context:id,session:0})
    &&& forall|i:usize|s.eval(Command::Attempt(id)).1==Action::Enrolled(i) ==>
        #[trigger]s.eval(Command::Attempt(id)).0.eval(Command::Ask(Input::InitiatorFirst,i)).1==
            Action::Forward(Call{channel:Input::InitiatorFirst,context:id,session:i})
}
pub proof fn multi_keeps_roles(a:Snapshot,b:Snapshot,id:usize)
    requires multi_slots(a,b),multi_eligible(a,id),
    ensures multi_eligible(b,id),
{
    assert(id<a.epochs.len());assert(b.epochs[id as int]==a.epochs[id as int]);
    assert(b.eval(Command::Ask(Input::ResponderFlight,id)).1==a.eval(Command::Ask(Input::ResponderFlight,id)).1);
    assert forall|i:usize|b.eval(Command::Attempt(id)).1==Action::Enrolled(i) implies
        #[trigger]b.eval(Command::Attempt(id)).0.eval(Command::Ask(Input::InitiatorFirst,i)).1==
        Action::Forward(Call{channel:Input::InitiatorFirst,context:id,session:i}) by{
        assert(a.eval(Command::Attempt(id)).1==Action::Enrolled(i));
        multi_roles(a,b,id,i);
    }
}
}
