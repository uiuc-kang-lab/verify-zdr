// Installed into the selected query-driver crate by the checker.
pub mod limited {
use super::*;
use super::meter::Guard;
use vstd::prelude::*;
verus! {
pub open spec fn idx(ch:Input)->u8 {
    match ch {Input::InitiatorFirst=>0, Input::InitiatorFinish=>1, Input::InitiatorSend=>2,
      Input::InitiatorReceive=>3, Input::ResponderFlight=>4, Input::ResponderReceive=>5,
      Input::ResponderSend=>6,Input::Start=>7,Input::Context=>8,Input::Prologue=>9}
}
pub fn index(ch:Input)->(v:u8) ensures v==idx(ch),v<10 {
    match ch {Input::InitiatorFirst=>0, Input::InitiatorFinish=>1, Input::InitiatorSend=>2,
      Input::InitiatorReceive=>3, Input::ResponderFlight=>4, Input::ResponderReceive=>5,
      Input::ResponderSend=>6,Input::Start=>7,Input::Context=>8,Input::Prologue=>9}
}
pub proof fn lengths(ch:Input,n:u64) ensures meter::fits(idx(ch),n)==uniform::fits(ch,n as nat) {
    match ch { _=>{} }
}
pub open spec fn full(g:&Guard,ch:Input)->bool {
    let j=idx(ch); j<7 && g.used@[j as int]>=g.caps@[j as int]
}
pub fn step<P:PacketPort>(g:&mut Guard,d:&mut Driver,q:&mut PublicQueue,p:&mut P,
        cmd:Command,data:Buffers,word:u64)->(out:Option<(Action,Option<Vec<u8>>)>)
    requires old(g).valid(),old(d).valid(),
    ensures final(g).valid(),final(d).valid(),final(g).caps==old(g).caps,
        final(g).stopped==out.is_none(),
        out.is_none()==(old(g).stopped || uniform::cuts(old(d).snapshot(),cmd,data.data()) ||
           (old(d).snapshot().eval(cmd).1 matches Action::Forward(c) && full(old(g),c.channel))),
        old(d).snapshot().accounts(old(q).calls@) ==> final(d).snapshot().accounts(final(q).calls@),
        match out {
            None=>*final(d)==*old(d) && *final(q)==*old(q) && *final(p)==*old(p) && final(g).used==old(g).used,
            Some((a,answer))=>{
                let w=wire(a,data.data());
                &&& (final(d).snapshot(),a)==old(d).snapshot().eval(cmd)
                &&& w matches Some(w) ==> uniform::safe(w)
                &&& final(q).calls@==match a {Action::Forward(c)=>old(q).calls@.push(c),_=>old(q).calls@}
                &&& final(p).invocations()==match w {Some(w)=>old(p).invocations().push(w),None=>old(p).invocations()}
                &&& (final(p).state(),bytes(answer))==lift(P::game())(old(p).state(),w,word)
                &&& forall|i:int| 0<=i<7 ==> final(g).used@[i] as nat==old(g).used@[i] as nat+
                    if a matches Action::Forward(c) && idx(c.channel) as int==i {1nat} else {0nat}
            },
        }
{
    if g.stopped{return None;}
    proof {d.forward_projection(cmd);uniform::typed(d.snapshot().eval(cmd).1,data.data());}
    if let Command::Ask(ch,i)=cmd {
        if d.will_forward(ch,i) {
            let j=index(ch);
            let n=data.first.len() as u64;
            proof {lengths(ch,n);}
            if !g.admit(j,n) {return None;}
        }
    }
    Some(dispatch(d,q,p,cmd,data,word))
}
}
}
