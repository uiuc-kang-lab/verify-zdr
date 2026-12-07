// Candidate extension staged alongside PaddedAwaiting inside the client module.
verus! {
pub enum ReadResult {
    WrongCapacity,
    Stopped,
    Undelivered,
    Delivered(u8,usize),
}

impl<P:PaddedCrypto> PaddedAwaiting<P> {
    pub fn read_and_deliver<I:PaddedIo,D:PaddedHash>(self,io:&mut I,wire:&mut[u8],
        scratch:&mut[u8],dest:&mut[u8])->(result:ReadResult)
        requires self.valid(),
        ensures padded_ops::zero(final(scratch)@),
            !(result is Delivered) ==> padded_ops::zero(final(dest)@),
            (result is WrongCapacity)==(old(wire).len()!=self.approval().max_response+34),
            (result is WrongCapacity || result is Stopped) ==> final(io).observed()==old(io).observed(),
            result is WrongCapacity ==> final(io).received()==old(io).received() && final(wire)@==old(wire)@,
            result is Stopped ==> exists|n:int| 0<=n<final(wire).len() &&
                final(io).received()==old(io).received()+final(wire)@.take(n),
            !(result is WrongCapacity || result is Stopped) ==> {
                &&& final(io).received()==old(io).received()+final(wire)@
                &&& padded_effects::extension(old(io).observed(),final(io).observed(),
                    padded_effects::frame(D::digest(final(wire)@.skip(4))@))
            },
            result matches ReadResult::Delivered(status,n) ==> {
                let m=final(dest)@.take(n as int);
                let c=final(wire)@.skip(4);
                let raw=P::open_model(self.transport().receive_key(),0,Seq::empty(),c).unwrap();
                &&& final(io).observed()==old(io).observed()+padded_effects::frame(D::digest(c)@)
                &&& P::open_model(self.transport().receive_key(),0,Seq::empty(),c)==Some(raw)
                &&& raw.subrange(4,4+n as int)==m
                &&& n<=final(dest).len() && records::response_valid(m,self.request_id(),self.approval().max_response as usize)
                &&& status==m[9] && (status!=0 ==> n==10) && padded_ops::zero(final(dest)@.skip(n as int))
            },
    {
        composition::clear(scratch);
        composition::clear(dest);
        if wire.len()!=self.response_cap as usize+34 {return ReadResult::WrongCapacity;}
        if !crate::fixed_read::read(io,wire) {return ReadResult::Stopped;}
        match self.deliver::<I,D>(io,wire,scratch,dest) {
            Some((status,n))=>ReadResult::Delivered(status,n),
            None=>ReadResult::Undelivered,
        }
    }
}
}
