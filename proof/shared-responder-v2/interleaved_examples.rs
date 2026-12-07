// Only epoch zero changes on an otherwise invisible application step.
// Exercise reaching that epoch, reaching its neighbor, repair, and early stop.
use super::*;

verus! {
struct Ready { flags: (bool,bool), calls: Ghost<nat> }
impl PublicPort for Ready {
    type Command = bool;
    type Reply = bool;
    type State = (bool,bool);
    closed spec fn state(&self)->Self::State { self.flags }
    closed spec fn calls(&self)->nat { self.calls@ }
    open spec fn transition(s:Self::State,second:bool)->(Self::State,bool) {
        (s,if second {s.1} else {s.0})
    }
    fn dispatch(&mut self,second:bool)->(reply:bool) {
        self.calls=Ghost(self.calls@+1);
        if second {self.flags.1} else {self.flags.0}
    }
}

spec fn addressed() -> Related<Ready> {
    |l:(bool,bool),r:(bool,bool),second:bool| if second {l.1==r.1} else {l.0==r.0}
}
spec fn notify() -> Notify<Ready> { |_,_,_,_| Seq::empty() }
// If an honest notification also depends on the other epoch, matching only
// the addressed flag is insufficient even with identical public replies.
spec fn shared_notify() -> Notify<Ready> {
    |s:(bool,bool),_,_,_| seq![((0usize,0usize),s.0)]
}
proof fn guard_must_cover_private_notifications()
    ensures !preserves::<Ready>(addressed(),shared_notify())
{
    let l=(false,false); let r=(true,false);
    assert(addressed()(l,r,true));
    assert(connections::<Ready>(shared_notify(),l,true,l,false)[0].reply==Reply::Closed);
    assert(connections::<Ready>(shared_notify(),r,true,r,false)[0].reply==Reply::Connected);
    assert(!same_replies::<Ready>(shared_notify(),l,r,true));
}

spec fn example(app_flag:bool) -> Mixed<Ready,(),(),(),bool> {
    mixed::<Ready,(),(),(),bool>(app_flag,notify(), |_,_,_| (),
        |s:((bool,bool),()),_,write:bool,_| (((write && app_flag,s.0.1),()),false,Seq::empty()))
}

enum Order { Immediate, Repair, OtherFirst }
spec fn reached(order:Order) -> Host<bool,Move<Ready,bool>> {
    |h:HostHistory<bool>,_| if h.len()==0 { Action::Application(true) }
        else if order==Order::Repair && h.len()==1 { Action::Application(false) }
        else { Action::Handshake(order==Order::OtherFirst && h.len()==1) }
}

spec fn event(order:Order,n:nat) -> Option<Charge> {
    let start=((false,false),(),0nat);
    charge::<Ready,(),(),(),(),(),bool>(addressed(),example(false),example(true),
        |_| Some(((),Seq::empty())),reached(order),start,start,
        Seq::empty(),Seq::new(n,|_| ((),())))
}

spec fn history(flag:bool,order:Order,n:nat) -> History<bool> {
    run(example(flag),|_| Some(((),Seq::empty())),reached(order),
        ((false,false),(),0nat),Seq::empty(),Seq::new(n,|_| ()))
}

proof fn hidden_then_used_or_repaired()
    ensures preserves::<Ready>(addressed(),notify()), precise::<Ready>(addressed(),notify()),
        event(Order::Immediate,1).is_none(), history(false,Order::Immediate,1)==history(true,Order::Immediate,1),
        event(Order::Immediate,2)==Some(Charge::Responder), history(false,Order::Immediate,2)!=history(true,Order::Immediate,2),
        event(Order::Repair,3).is_none(), history(false,Order::Repair,3)==history(true,Order::Repair,3),
        event(Order::OtherFirst,2).is_none(), history(false,Order::OtherFirst,2)==history(true,Order::OtherFirst,2),
        event(Order::OtherFirst,3)==Some(Charge::Responder), history(false,Order::OtherFirst,3)!=history(true,Order::OtherFirst,3),
{
    reveal_with_fuel(charge,4);
    reveal_with_fuel(run,4);
    assert(history(false,Order::Immediate,2)[1].public!=history(true,Order::Immediate,2)[1].public);
    assert(history(false,Order::OtherFirst,3)[2].public!=history(true,Order::OtherFirst,3)[2].public);
}
}
