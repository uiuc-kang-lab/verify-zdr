// Joined to the original packet scheduler (whose owner/ledger contracts are checked in the same crate).
verus! {
pub open spec fn native_second_wire(wire:Seq<u8>)->bool {
    wire.len()==52 && wire[0]==0 && wire[1]==0 && wire[2]==0 && wire[3]==48
}

pub open spec fn native_read_cut(offset:int)->ReadStatus {
    if offset<4 { ReadStatus::Need((4-offset) as usize) }
    else if offset<52 { ReadStatus::Need((52-offset) as usize) } else { ReadStatus::Ready }
}

proof fn cursor_cut(wire:Seq<u8>,k:int)
    requires native_second_wire(wire), 0<=k<=52,
    ensures application_frame::cut(application_frame::Phase::SecondFlight,wire.take(k))==native_read_cut(k),
{
    if k>=4 {
        assert(wire.take(k)[0]==0 && wire.take(k)[1]==0 && wire.take(k)[2]==0 && wire.take(k)[3]==48);
    }
}

pub open spec fn flight_progress(before:Lane,after:Lane,part:Seq<u8>)->bool {
    before.stage()==Stage::Reading(application_frame::Phase::SecondFlight)
        && before.read_cut().is_some() && before.read_cut().unwrap() is Need
        && 0<part.len()<=before.read_cut().unwrap()->Need_0 ==> {
            let joined=before.prefix()+part;
            let cut=application_frame::cut(application_frame::Phase::SecondFlight,joined);
            &&& after.prefix()==joined && after.read_cut()==Some(cut)
            &&& cut is Need || cut is Ready ==> after.stage()==Stage::Reading(application_frame::Phase::SecondFlight)
        }
}

impl<G:TrafficOracle,P:PublicProjection,H:Digest> Scheduler<G,P,H> where G::Reply:SecondReply {
    pub closed spec fn native_second_cursor(&self,id:usize,wire:Seq<u8>,k:int)->bool {
        &&& native_second_wire(wire) && 0<=k<=52
        &&& self.position(Side::Client,id)==Position::Application(Stage::Reading(application_frame::Phase::SecondFlight))
        &&& self.owned_lane(Side::Client,id) matches Some(l)
            && l.stage()==Stage::Reading(application_frame::Phase::SecondFlight) && l.prefix()==wire.take(k)
            && l.read_cut()==Some(native_read_cut(k))
    }

    pub fn begin_second(&mut self,id:usize,Ghost(wire):Ghost<Seq<u8>>)
        requires old(self).valid(),native_second_wire(wire),old(self).position(Side::Client,id)==Position::FirstFlush,
        ensures final(self).valid(),final(self).native_second_cursor(id,wire,0),
            final(self).ledger()==old(self).ledger(),
    {
        self.first_flush(id,true);
        assert(wire.take(0) =~= Seq::<u8>::empty());
    }

    pub fn advance_second(&mut self,id:usize,part:&[u8],Ghost(wire):Ghost<Seq<u8>>,Ghost(k):Ghost<int>)
        requires old(self).valid(),old(self).native_second_cursor(id,wire,k),k<52,
            0<part.len()<=native_read_cut(k)->Need_0,
            part@==wire.subrange(k,k+part.len()),
        ensures final(self).valid(),final(self).native_second_cursor(id,wire,k+part.len()),
            final(self).ledger()==old(self).ledger(),final(self).finished()==old(self).finished(),
    {
        let ghost before=self.owned_lane(Side::Client,id).unwrap();
        self.step(Side::Client,id,Event::Read(Transfer::Progress(part)));
        proof {
            assert(before.prefix()+part@ =~= wire.take(k+part.len()));
            cursor_cut(wire,k+part.len());
        }
    }

    pub fn retry_second(&mut self,id:usize,Ghost(wire):Ghost<Seq<u8>>,Ghost(k):Ghost<int>)
        requires old(self).valid(),old(self).native_second_cursor(id,wire,k),k<52,
        ensures final(self).valid(),final(self).native_second_cursor(id,wire,k),
            final(self).ledger()==old(self).ledger(),final(self).finished()==old(self).finished(),
    {
        self.step(Side::Client,id,Event::Read(Transfer::Interrupted));
    }

    pub fn zero_second(&mut self,id:usize,Ghost(wire):Ghost<Seq<u8>>,Ghost(k):Ghost<int>,future:Vec<Scheduled>)
        requires old(self).valid(),old(self).native_second_cursor(id,wire,k),k<52,
        ensures final(self).valid(),final(self).terminal(Side::Client,id),
            excluded_suffix(old(self).ledger(),final(self).ledger(),Side::Client,id),
    {
        self.interrupt_flight(Side::Client,id,true);
        self.isolation_over_schedule(Side::Client,id,future);
    }
    /// Construct every proper byte cut without assuming a preexisting cursor at that offset.
    pub fn stop_at_offset(&mut self,id:usize,wire:&[u8],cut:usize,future:Vec<Scheduled>)
        requires old(self).valid(),native_second_wire(wire@),cut<52,
            old(self).position(Side::Client,id)==Position::FirstFlush,
        ensures final(self).valid(),final(self).terminal(Side::Client,id),
            excluded_suffix(old(self).ledger(),final(self).ledger(),Side::Client,id),
    {
        self.begin_second(id,Ghost(wire@));
        let mut n:usize=0;
        while n<cut
            invariant n<=cut, cut<52, native_second_wire(wire@),
                self.valid(), self.native_second_cursor(id,wire@,n as int), self.ledger()==old(self).ledger(),
            decreases cut-n,
        {
            let one=[wire[n]];
            let part=one.as_slice();
            assert(part@ =~= wire@.subrange(n as int,n+1));
            self.advance_second(id,part,Ghost(wire@),Ghost(n as int));
            n+=1;
        }
        self.zero_second(id,Ghost(wire@),Ghost(cut as int),future);
    }

}
}
