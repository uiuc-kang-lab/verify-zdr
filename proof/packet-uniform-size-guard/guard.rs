// Included alongside the original typed dispatch and the receive-only predecessor.
pub mod uniform {
use super::*;
use vstd::prelude::*;

verus! {
pub open spec fn fits(ch:Input,n:nat)->bool {
    match ch {
        Input::InitiatorSend=>9<=n<=16401,
        Input::ResponderSend=>10<=n<=61450,
        _=>size_ok(ch,n),
    }
}
pub open spec fn safe(w:Wire)->bool {
    match w.call.channel {
        Input::InitiatorSend|Input::ResponderSend=>w.body matches Value::Send(v,_,_) && fits(w.call.channel,v.len()),
        _=>admissible(w),
    }
}
pub open spec fn all(rows:Seq<Wire>)->bool {
    forall|i:int| 0<=i<rows.len() ==> #[trigger] safe(rows[i])
}
pub open spec fn cuts(s:Snapshot,cmd:Command,data:Data)->bool {
    match wire(s.eval(cmd).1,data) {Some(w)=>!safe(w),None=>false}
}
fn within(ch:Input,data:&Buffers)->(ok:bool)
    ensures ok==fits(ch,data.data().first.len()) {
    match ch {
        Input::InitiatorSend=>9<=data.first.len() && data.first.len()<=16401,
        Input::ResponderSend=>10<=data.first.len() && data.first.len()<=61450,
        _=>candidate_fits(ch,data),
    }
}
pub proof fn typed(a:Action,body:Data)
    ensures match wire(a,body) {
        None=>true,Some(w)=>safe(w)==fits(w.call.channel,body.first.len()),
    } {
    if let Action::Forward(c)=a {match c.channel { _=>{} }}
}
// On a size miss, reuse original readiness before deciding to stop. An
// unavailable input produces the same ordinary refusal as original dispatch.
pub fn checked<P:PacketPort>(stopped:&mut bool,d:&mut Driver,queue:&mut PublicQueue,port:&mut P,
    cmd:Command,data:Buffers,coin:u64)->(out:Option<(Action,Option<Vec<u8>>)>)
    requires old(d).valid(),
    ensures final(d).valid(),out.is_none()==*final(stopped),
        *final(stopped)==(*old(stopped)||cuts(old(d).snapshot(),cmd,data.data())),
        old(d).snapshot().accounts(old(queue).calls@) ==> final(d).snapshot().accounts(final(queue).calls@),
        all(old(port).invocations()) ==> all(final(port).invocations()),
        match out {
            None=> *final(d)==*old(d) && *final(queue)==*old(queue) && *final(port)==*old(port),
            Some((a,reply))=>{
                let event=wire(a,data.data());
                &&& event matches Some(w) ==> safe(w)
                &&& (final(d).snapshot(),a)==old(d).snapshot().eval(cmd)
                &&& final(queue).calls@==match a {Action::Forward(c)=>old(queue).calls@.push(c),_=>old(queue).calls@}
                &&& final(port).invocations()==match event {Some(w)=>old(port).invocations().push(w),None=>old(port).invocations()}
                &&& (final(port).state(),bytes(reply))==lift(P::game())(old(port).state(),event,coin)
            },
        } {
    if *stopped {return None;}
    proof { d.forward_projection(cmd); typed(d.snapshot().eval(cmd).1,data.data()); }
    if let Command::Ask(ch,i)=cmd {
        if !within(ch,&data) && d.will_forward(ch,i) { *stopped=true; return None; }
    }
    let out=dispatch(d,queue,port,cmd,data,coin);
    proof {
        if let Some(w)=wire(out.0,data.data()) {
            assert(safe(w));
            let rows=port.invocations();
            if all(old(port).invocations()) {
                assert forall|j:int| 0<=j<rows.len() implies #[trigger] safe(rows[j]) by {
                    if j<old(port).invocations().len() {assert(rows[j]==old(port).invocations()[j]);}
                }
            }
        }
    }
    Some(out)
}
}
}
