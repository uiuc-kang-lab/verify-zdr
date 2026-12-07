use super::*;

verus! {
pub enum Command { Transfer(usize), Return(bool) }
pub enum Observed { Bytes(Vec<u8>), Applied(bool) }
pub open spec fn describes(cmd:Command,row:Observed,prior:Option<owned_records::Write>)->bool {
    match (cmd,row) {
        (Command::Transfer(n),Observed::Bytes(b))=>b.len()==0 || (prior matches Some(w)
            && b.len()==n && b@==w.wire().subrange(w.cursor() as int,w.cursor()+n)),
        (Command::Return(_),Observed::Applied(_))=>true,
        _=>false,
    }
}

impl<'p,C:client::Primitives,G:RawPort,R:ApplicationRoute,H:Checkpoint,P:PrivatePort<H>>
Sessions<'p,C,G,R,H,P> {
    pub open spec fn publication(&self,socket:usize)->Option<(Address,Seq<u8>)> {
        if socket>=self.seats().len() {None} else {
        match self.seats()[socket as int].account() {
            Account::Active(w) if w.response().is_some()=>Some((Address{
                context:w.order().ep().context,attempt:w.order().ep().attempt,socket:w.order().socket()},
                w.response().unwrap().produced().bytes())),
            _=>None,
        }}
    }
    // Run any prefix of the receipt writer's actual transfer/return schedule.
    pub fn write_then_poll(&mut self,a:Address,commands:&[Command],Ghost(s):Ghost<e::State<()>>)
        ->(out:(Vec<Observed>,Ghost<Option<PrivateResult<H>>>,Ghost<Seq<Option<owned_records::Write>>>))
        requires old(self).valid(),e::coherent(s),s.0.awaiting_receipt.contains_key(key(a)),
            old(self).publication(a.socket)==Some((a,s.0.awaiting_receipt[key(a)].record)),
        ensures final(self).valid(),out.0.len()==commands.len(),out.2@.len()==commands.len(),
            forall|i:int| 0<=i<commands.len() ==> describes(commands@[i],#[trigger] out.0@[i],out.2@[i]),
            ({let next=poll(s,a,out.1@.is_some());
                &&& e::coherent(next.0) && next.0.1==s.1
                &&& (out.1@.is_none() ==> next.0==s && next.2.len()==0
                    && final(self).publication(a.socket)==old(self).publication(a.socket))
                &&& (out.1@ matches Some(v) ==> {
                    let record=s.0.awaiting_receipt[key(a)].record;
                    &&& v.valid::<C>() && v.response().produced().bytes()==record
                    &&& next.2==seq![joint::PrivateReply{address:(a.attempt,a.context),reply:joint::Reply::Record(record)}]
                    &&& next.0.0.awaiting_receipt==s.0.awaiting_receipt.remove(key(a))
                    &&& final(self).seats()[a.socket as int].port().delivered()==
                        old(self).seats()[a.socket as int].port().delivered().push(record)
                })
            }),
    {
        let mut rows=Vec::new();
        let mut i=0usize;
        let ghost mut snapshots=Seq::<Option<owned_records::Write>>::empty();
        while i<commands.len()
            invariant i<=commands.len(), rows.len()==i, snapshots.len()==i,
                forall|j:int| 0<=j<i ==> describes(commands@[j],#[trigger] rows@[j],snapshots[j]), self.valid(),self.seats().len()==old(self).seats().len(),
                self.publication(a.socket)==old(self).publication(a.socket),
                a.socket<self.seats().len(),self.seats()[a.socket as int].port()==old(self).seats()[a.socket as int].port(),
            decreases commands.len()-i,
        {
            let ghost prior=self.seats()[a.socket as int].writer(Output::Receipt);
            let row=match &commands[i] {
                Command::Transfer(n)=>Observed::Bytes(self.progress(a.socket,Output::Receipt,*n)),
                Command::Return(ok)=>Observed::Applied(self.returned(a.socket,Output::Receipt,*ok)),
            };
            assert(describes(commands@[i as int],row,prior));
            proof {snapshots=snapshots.push(prior);}
            rows.push(row);i+=1;
        }
        let r=self.receipt_poll(a,Ghost(s));
        (rows,r,Ghost(snapshots))
    }
}
}
