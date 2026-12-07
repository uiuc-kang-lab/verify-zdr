// This supplement lives inside the original scheduler crate so that it can
// reduce the closed eval relation. No executor code is changed here.
verus! {
pub open spec fn retained_open_setup(e:usize,c:usize)->Snapshot{
    let s=Snapshot::empty(e,c);
    let s=s.eval(Command::Ask(Input::Start,0)).0;
    let s=s.eval(Command::Feedback(Input::Start,0,Feedback::Output)).0;
    let s=s.eval(Command::Epoch).0;
    let s=s.eval(Command::Ask(Input::Context,0)).0;
    let s=s.eval(Command::Feedback(Input::Context,0,Feedback::Output)).0;
    let s=s.eval(Command::Ask(Input::Prologue,0)).0;
    s.eval(Command::Feedback(Input::Prologue,0,Feedback::Output)).0
}
pub proof fn retained_roles(e:usize,c:usize)
    requires e>0,c>0,
    ensures ({
        let s=retained_open_setup(e,c);let attempt=s.eval(Command::Attempt(0));
        &&& s.eval(Command::Ask(Input::Start,0))==(s,Action::Refused)
        &&& s.eval(Command::Ask(Input::Context,0))==(s,Action::Refused)
        &&& s.eval(Command::Ask(Input::Prologue,0))==(s,Action::Refused)
        &&& s.eval(Command::Ask(Input::ResponderFlight,0)).1==Action::Forward(Call{channel:Input::ResponderFlight,context:0,session:0})
        &&& attempt.1==Action::Enrolled(0)
        &&& attempt.0.eval(Command::Ask(Input::InitiatorFirst,0)).1==Action::Forward(Call{channel:Input::InitiatorFirst,context:0,session:0})
        &&& Snapshot::empty(e,c).eval(Command::Ask(Input::ResponderFlight,0)).1==Action::Refused
    }),
{
    let s=Snapshot::empty(e,c);
    assert(s.boot==Phase::Fresh && s.epochs.len()==0 && s.attempts.len()==0);
    let start=s.eval(Command::Ask(Input::Start,0));
    assert(start.1 is Forward && start.0.boot==Phase::Pending);
    let output=start.0.eval(Command::Feedback(Input::Start,0,Feedback::Output));assert(output.0.boot==Phase::Open);
    let enroll=output.0.eval(Command::Epoch);assert(enroll.1==Action::Enrolled(0));assert(enroll.0.epochs[0]==Snapshot::fresh(0));
    let context=enroll.0.eval(Command::Ask(Input::Context,0));assert(context.1 is Forward);assert(context.0.phase(Input::Context,0)==Phase::Pending);
    let copen=context.0.eval(Command::Feedback(Input::Context,0,Feedback::Output));assert(copen.0.phase(Input::Context,0)==Phase::Open);
    let prologue=copen.0.eval(Command::Ask(Input::Prologue,0));assert(prologue.1 is Forward);assert(prologue.0.phase(Input::Prologue,0)==Phase::Pending);
    let ready=prologue.0.eval(Command::Feedback(Input::Prologue,0,Feedback::Output)).0;
    assert(ready==retained_open_setup(e,c));assert(ready.phase(Input::Prologue,0)==Phase::Open);
    assert(ready.phase(Input::ResponderFlight,0)==Phase::Fresh);
    let a=ready.eval(Command::Attempt(0));assert(a.1==Action::Enrolled(0));assert(a.0.attempts[0]==Snapshot::fresh(0));
    assert(a.0.permits(Input::InitiatorFirst,0));
}
}
verus! {
// In an already-open driver, the newly enrolled context can have any index.
// Other contexts and attempts remain in the live snapshot.
pub open spec fn retained_context(s:Snapshot,id:usize)->Snapshot{
    let s=s.eval(Command::Epoch).0;let s=s.eval(Command::Ask(Input::Context,id)).0;
    let s=s.eval(Command::Feedback(Input::Context,id,Feedback::Output)).0;
    let s=s.eval(Command::Ask(Input::Prologue,id)).0;
    s.eval(Command::Feedback(Input::Prologue,id,Feedback::Output)).0
}
pub proof fn retained_context_roles(s:Snapshot,id:usize,attempt:usize)
    requires s.eval(Command::Epoch).1==Action::Enrolled(id),s.eval(Command::Epoch).0.eval(Command::Ask(Input::Context,id)).1 is Forward,
    ensures ({
        let ready=retained_context(s,id);let a=ready.eval(Command::Attempt(id));
        &&& ready.eval(Command::Ask(Input::Start,0))==(ready,Action::Refused)
        &&& ready.eval(Command::Ask(Input::Context,id))==(ready,Action::Refused)
        &&& ready.eval(Command::Ask(Input::Prologue,id))==(ready,Action::Refused)
        &&& ready.eval(Command::Ask(Input::ResponderFlight,id)).1==Action::Forward(Call{channel:Input::ResponderFlight,context:id,session:0})
        &&& a.1==Action::Enrolled(attempt) ==> a.0.eval(Command::Ask(Input::InitiatorFirst,attempt)).1==
                Action::Forward(Call{channel:Input::InitiatorFirst,context:id,session:attempt})
    }),
{
    let e=s.eval(Command::Epoch).0;assert(id==s.epochs.len());assert(e.epochs[id as int]==Snapshot::fresh(id));
    let ctx=e.eval(Command::Ask(Input::Context,id)).0;assert(e.boot==Phase::Open);assert(ctx.phase(Input::Context,id)==Phase::Pending);
    let open=ctx.eval(Command::Feedback(Input::Context,id,Feedback::Output)).0;assert(open.phase(Input::Context,id)==Phase::Open);
    let pro=open.eval(Command::Ask(Input::Prologue,id));assert(pro.1 is Forward);assert(pro.0.phase(Input::Prologue,id)==Phase::Pending);
    let ready=pro.0.eval(Command::Feedback(Input::Prologue,id,Feedback::Output)).0;assert(ready==retained_context(s,id));
    assert(ready.phase(Input::Prologue,id)==Phase::Open);assert(ready.phase(Input::ResponderFlight,id)==Phase::Fresh);
    let a=ready.eval(Command::Attempt(id));if a.1==Action::Enrolled(attempt){
        assert(attempt==ready.attempts.len());assert(a.0.attempts[attempt as int]==Snapshot::fresh(id));
        assert(a.0.permits(Input::InitiatorFirst,attempt));
    }
}
}
