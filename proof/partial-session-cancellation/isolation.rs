// Appended inside the actual governed scheduler crate so operation contracts can name the boundary.
verus! {

pub open spec fn terminal_position(p: Position) -> bool {
    p == Position::Closed || p == Position::Application(Stage::Closed)
}

pub open spec fn excluded_step(before: Seq<Call>, after: Seq<Call>, side: Side, id: usize) -> bool {
    before == after || (after.len() > 0 && after == before.push(after.last())
                        && !application_lane::lane_call(side, id, after.last()))
}

pub open spec fn excluded_suffix(before: Seq<Call>, after: Seq<Call>, side: Side, id: usize) -> bool {
    &&& before.len() <= after.len()
    &&& before == after.take(before.len() as int)
    &&& forall|i:int| before.len() <= i < after.len() ==> !application_lane::lane_call(side,id,#[trigger] after[i])
}

proof fn extend_exclusion(start: Seq<Call>, mid: Seq<Call>, end: Seq<Call>, side: Side, id: usize)
    requires excluded_suffix(start,mid,side,id), excluded_step(mid,end,side,id),
    ensures excluded_suffix(start,end,side,id),
{
    assert(start =~= end.take(start.len() as int));
    assert forall|i:int| start.len() <= i < end.len()
        implies !application_lane::lane_call(side,id,#[trigger] end[i]) by {
        if i < mid.len() { assert(end[i] == mid[i]); }
        else { assert(end[i] == end.last()); }
    }
}

impl<G:TrafficOracle,P:PublicProjection,H:Digest> Scheduler<G,P,H> where G::Reply:SecondReply {
    pub open spec fn terminal(&self,side:Side,id:usize)->bool {
        terminal_position(self.position(side,id))
    }

    pub open spec fn absorbs(&self,previous:&Self)->bool {
        forall|side:Side,id:usize| #[trigger] previous.terminal(side,id) ==>
            self.terminal(side,id) && excluded_step(previous.ledger(),self.ledger(),side,id)
    }

    pub closed spec fn waiting_flight(&self,side:Side,id:usize)->bool {
        match side {
            Side::Server => self.position(side,id)==Position::FirstRead
                && flight_sessions::first_read_pool::waiting(self.sessions.slot(id)),
            Side::Client => self.position(side,id)==Position::Application(Stage::Reading(application_frame::Phase::SecondFlight))
                && (self.owned_lane(side,id) matches Some(l) && (l.read_cut() matches Some(ReadStatus::Need(_)))),
        }
    }

    pub open spec fn pending_effect(&self,prior:&Self,side:Side,id:usize,stop:bool)->bool {
        prior.waiting_flight(side,id) ==> {
            &&& self.ledger()==prior.ledger() && self.finished()==prior.finished()
            &&& if stop { self.terminal(side,id) } else { self.waiting_flight(side,id) }
        }
    }

    pub open spec fn handshake_operation(&self,prior:&Self,op:Scheduled)->bool {
        match op {
            Scheduled::ReadFirst(id,first::Transfer::Stopped) => self.pending_effect(prior,Side::Server,id,true),
            Scheduled::ReadFirst(id,first::Transfer::Interrupted) | Scheduled::Respond(id)
                => self.pending_effect(prior,Side::Server,id,false),
            Scheduled::Application(Side::Client,id,Event::Read(Transfer::Stopped))
                => self.pending_effect(prior,Side::Client,id,true),
            Scheduled::Application(Side::Client,id,Event::Read(Transfer::Interrupted))
                | Scheduled::Application(Side::Client,id,Event::Dispatch)
                => self.pending_effect(prior,Side::Client,id,false),
            _ => true,
        }
    }

    pub fn flight_needs_input(&self,side:Side,id:usize)->(waiting:bool)
        requires self.valid(), ensures waiting == self.waiting_flight(side,id),
    {
        let position = self.status(side,id);
        let candidate = match side {
            Side::Server => matches!(position,Position::FirstRead),
            Side::Client => matches!(position,Position::Application(Stage::Reading(application_frame::Phase::SecondFlight))),
        };
        candidate && self.next_read(side,id).is_some()
    }

    /// Observing a retry or EOF consumes only a pending read. Every already completed game call survives.
    pub fn interrupt_flight(&mut self,side:Side,id:usize,eof:bool)->(applied:bool)
        requires old(self).valid(),
        ensures final(self).valid(), applied == old(self).waiting_flight(side,id),
            final(self).ledger()==old(self).ledger(), final(self).finished()==old(self).finished(),
            !applied ==> *final(self)==*old(self),
            applied ==> final(self).preserves_peers(old(self),side,id),
            applied && eof ==> final(self).terminal(side,id),
            applied && !eof ==> final(self).waiting_flight(side,id),
    {
        if !self.flight_needs_input(side,id) { return false; }
        match side {
            Side::Server => {
                self.read_first(id,if eof { first::Transfer::Stopped } else { first::Transfer::Interrupted });
            },
            Side::Client => {
                self.step(side,id,Event::Read(if eof {Transfer::Stopped} else {Transfer::Interrupted}));
            },
        }
        true
    }

    /// Run the original normal operation, keeping its exact public result.
    pub fn isolated_step(&mut self,op:Scheduled)->(out:PublicStep<G::Reply>)
        requires old(self).valid(),
        ensures final(self).valid(), final(self).absorbs(old(self)), final(self).handshake_operation(old(self),op),
            may_append(old(self).ledger(),final(self).ledger(),old(self).potential(&op)),
    {
        self.perform_observed(op)
    }

    pub fn isolation_over_schedule(&mut self,side:Side,id:usize,mut operations:Vec<Scheduled>)
        requires old(self).valid(), old(self).terminal(side,id),
        ensures final(self).valid(), final(self).terminal(side,id),
            excluded_suffix(old(self).ledger(),final(self).ledger(),side,id),
    {
        let ghost start = self.ledger();
        assert(start =~= start.take(start.len() as int));
        operations.reverse();
        while operations.len() > 0
            invariant self.valid(), self.terminal(side,id), excluded_suffix(start,self.ledger(),side,id),
            decreases operations.len(),
        {
            let ghost before = *self;
            self.isolated_step(operations.pop().unwrap());
            proof { extend_exclusion(start,before.ledger(),self.ledger(),side,id); }
        }
    }
}
}
