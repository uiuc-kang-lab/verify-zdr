// Appended to the original scheduler crate. Every command invokes its normal entry point.
verus! {
pub enum Scheduled<'a> {
    Setup(Command), Initiate(usize), WriteFirst(usize, first::Transfer<usize>), FirstFlush(usize,bool),
    Open(usize), ReadFirst(usize,first::Transfer<&'a [u8]>), Respond(usize),
    Application(Side,usize,Event<'a>),
}

impl<G: TrafficOracle,P: PublicProjection,H: Digest> Scheduler<G,P,H> where G::Reply: SecondReply {
    pub fn perform(&mut self, op: Scheduled)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).same_capacity(old(self)),
            old(self).applications().len() <= final(self).applications().len() <= old(self).applications().len() + 1,
            !(op is Application) ==> final(self).applications() == old(self).applications(),
    {
        match op {
            Scheduled::Setup(cmd) => { self.setup(cmd); },
            Scheduled::Initiate(id) => { self.initiate(id); },
            Scheduled::WriteFirst(id,t) => { self.write_first(id,t); },
            Scheduled::FirstFlush(id,ok) => { self.first_flush(id,ok); },
            Scheduled::Open(id) => { self.open_responder(id); },
            Scheduled::ReadFirst(id,t) => { self.read_first(id,t); },
            Scheduled::Respond(id) => { self.respond(id); },
            Scheduled::Application(side,id,event) => { self.step(side,id,event); },
        }
    }

    // Consume a finite list in the supplied order. Queries of the read/write
    // windows or status take shared references and have no effect on the bound.
    pub fn replay(&mut self, mut ops: Vec<Scheduled>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).same_capacity(old(self)),
            old(self).applications().len() <= final(self).applications().len() <= old(self).applications().len() + ops.len(),
            forall|id: usize| #[trigger] first::flight_history::within_budget(final(self).applications(),
                final(self).capacity(Side::Server),final(self).capacity(Side::Client),id),
    {
        let ghost before = self.applications().len();
        let ghost size = ops.len();
        ops.reverse();
        while ops.len() > 0
            invariant self.valid(), self.same_capacity(old(self)),
                before <= self.applications().len(), self.applications().len() + ops.len() <= before + size,
            decreases ops.len(),
        {
            let op = ops.pop().unwrap();
            self.perform(op);
        }
        assert forall|id: usize| #[trigger] first::flight_history::within_budget(self.applications(),
            self.capacity(Side::Server),self.capacity(Side::Client),id) by { self.application_budget(id); }
    }
}
}
