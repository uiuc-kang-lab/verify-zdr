// This method never starts a different producer or preselects a short count.
verus! {
impl<P:Primitives,N:Initiator,H:Handler,I:Io,S:Raw,M:Monitor,D:Hash> Driver<P,N,H,I,S,M,D>{
    pub fn returned(&mut self,at:Address)->(out:Option<(confined_boundary::stream::Step,Vec<u8>)>)
        requires old(self).valid(),
        ensures final(self).valid(),crate::ownership::ids(final(self).lanes())==crate::ownership::ids(old(self).lanes()),
            final(self).ledger().history()==old(self).ledger().history(),
            final(self).ledger().target()==old(self).ledger().target(),final(self).ledger().status()==old(self).ledger().status(),
            (final(self).ledger().failure() matches Some(c::Failure::Finish(_))) ==
                (old(self).ledger().failure() matches Some(c::Failure::Finish(_))),
            match out{
                None=>final(self).ledger().fine()==old(self).ledger().fine(),
                Some((k,v))=>{
                    let f=final(self).ledger().fine().last();
                    &&& final(self).ledger().fine().drop_last()==old(self).ledger().fine()
                    &&& final(self).ledger().fine().len()==old(self).ledger().fine().len()+1
                    &&& crate::ownership::entry(f,crate::ownership::ids(final(self).lanes()))
                    &&& f.address==at && f.returned.result==k && f.returned.accepted==v@
                },
            },
    {
        let outcome=self.run(at,Op::Raw,&[]);
        match outcome{
            Out::Header(step)=>{
                let part=match step{
                    confined_boundary::stream::Step::Progress(n) if n>0=>{
                        self.lanes[at.0].committed_tail(n)
                    },
                    _=>Vec::new(),
                };
                Some((step,part))
            },
            _=>None,
        }
    }
    pub fn private_cut(&self)->(b:Option<bool>)
        requires self.valid(),
        ensures b==if (self.ledger().failure() matches Some(c::Failure::Finish(_))) && !tape::vote(self.ledger().history(),self.ledger().target(),self.ledger().status()){None}else{
            Some(tape::vote(self.ledger().history(),self.ledger().target(),self.ledger().status()))},
    {self.book.private_status()}
}
}
