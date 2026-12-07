// The checked packet-environment dispatch, including the original queue,
// scheduler and port update, is in the surrounding module.
verus! {
pub open spec fn size_ok(ch:Input,n:nat)->bool {
    match ch {
        Input::ResponderFlight|Input::InitiatorFinish=>n==16,
        Input::InitiatorReceive=>26<=n<=61466,
        Input::ResponderReceive=>25<=n<=16417,
        _=>true,
    }
}
pub open spec fn admissible(w:Wire)->bool {
    match w.call.channel {
        Input::InitiatorFinish|Input::ResponderFlight=>
            w.body matches Value::Peer(_,v) && size_ok(w.call.channel,v.len()),
        Input::InitiatorReceive|Input::ResponderReceive=>
            w.body matches Value::Receive(_,v) && size_ok(w.call.channel,v.len()),
        _=>true,
    }
}
pub open spec fn clean(wires:Seq<Wire>)->bool {
    forall|i:int| 0<=i<wires.len() ==> #[trigger] admissible(wires[i])
}
fn candidate_fits(ch:Input,buf:&Buffers)->(ok:bool)
    ensures ok==size_ok(ch,buf.data().first.len()) {
    let n=buf.first.len();
    match ch {
        Input::ResponderFlight|Input::InitiatorFinish=>n==16,
        Input::InitiatorReceive=>26<=n && n<=61466,
        Input::ResponderReceive=>25<=n && n<=16417,
        _=>true,
    }
}

// An observer can use this gate with a retained scheduler. No oversized
// accepted command reaches an oracle. Already-refused commands keep their
// genuine refusal, since their unused buffer is never a protocol input.
pub fn guarded<P:PacketPort>(stopped:&mut bool,d:&mut Driver,queue:&mut PublicQueue,
    port:&mut P,cmd:Command,data:Buffers,coin:u64)->(out:Option<(Action,Option<Vec<u8>>)>)
    requires old(d).valid(),
    ensures final(d).valid(),out.is_none()==*final(stopped),
        out.is_none()==(*old(stopped) || match cmd {
            Command::Ask(ch,i)=>old(d).permitted(ch,i) && !size_ok(ch,data.data().first.len()),_=>false}),
        old(d).snapshot().accounts(old(queue).calls@) ==> final(d).snapshot().accounts(final(queue).calls@),
        clean(old(port).invocations()) ==> clean(final(port).invocations()),
        match out {
            None=> *final(d)==*old(d) && *final(queue)==*old(queue) && *final(port)==*old(port),
            Some((a,reply))=>{
                let event=wire(a,data.data());
                &&& event matches Some(w) ==> admissible(w)
                &&& (final(d).snapshot(),a)==old(d).snapshot().eval(cmd)
                &&& final(queue).calls@==match a {
                    Action::Forward(c)=>old(queue).calls@.push(c), _=>old(queue).calls@}
                &&& final(port).invocations()==match event {Some(w)=>old(port).invocations().push(w),None=>old(port).invocations()}
                &&& (final(port).state(),bytes(reply))==lift(P::game())(old(port).state(),event,coin)
            },
        } {
    if *stopped {return None;}
    if let Command::Ask(ch,id)=cmd {
        if !candidate_fits(ch,&data) && d.will_forward(ch,id) {
            *stopped=true;return None;
        }
    }
    let out=dispatch(d,queue,port,cmd,data,coin);
    proof {
        if let Some(w)=wire(out.0,data.data()) {
            assert(admissible(w));
            if clean(old(port).invocations()) {
                let rows=port.invocations();
                assert forall|i:int| 0<=i<rows.len() implies #[trigger] admissible(rows[i]) by {
                    if i<old(port).invocations().len() {assert(rows[i]==old(port).invocations()[i]);}
                }
            }
        }
    }
    Some(out)
}
}
