// Included inside the staged boundary's client module.
verus! {
impl<P:PaddedCrypto> Established<PaddedChannel<P>> {
    /// Seal into the existing framed allocation and submit that whole slice.
    pub fn send_framed_request<I:PaddedIo>(self, io:&mut I, id:&[u8;8], body:&[u8],
        original:&mut[u8], scratch:&mut[u8], wire:&mut[u8])
        -> (result:Result<PaddedAwaiting<P>, padded_effects::Error>)
        requires self.valid(),
        ensures
            padded_ops::zero(final(original)@) && padded_ops::zero(final(scratch)@),
            final(io).received()==old(io).received(),
            match result {
                Err(padded_effects::Error::Protocol) =>
                    padded_ops::zero(final(wire)@) && final(io).observed()==old(io).observed(),
                _ => {
                    let cipher=final(wire)@.skip(4);
                    &&& final(wire).len()==self.approval().max_request+33
                    &&& final(wire)@==padded_effects::frame(cipher)
                    &&& exists|plain:Seq<u8>| cipher==#[trigger] P::seal_model(
                        self.transport().send_key(),0,Seq::empty(),plain) &&
                        plain.subrange(4,4+padded_packet::request(id@,body@).len() as int)
                            ==padded_packet::request(id@,body@)
                    &&& padded_effects::extension(old(io).observed(),final(io).observed(),final(wire)@)
                    &&& match result {
                        Ok(next) => {
                            &&& next.valid() && next.approval()==self.approval()
                            &&& next.request_id()==id@ && next.request_record()==padded_packet::request(id@,body@)
                            &&& next.transport().session()==self.transport().session()
                            &&& next.transport().endpoint()==self.transport().endpoint()
                            &&& next.transport().transcript()==self.transport().transcript()
                            &&& cipher==P::seal_model(self.transport().send_key(),0,Seq::empty(),next.transport().sent()[0])
                            &&& final(io).observed()==old(io).observed()+final(wire)@
                        },
                        Err(e) => e==padded_effects::Error::Io,
                    }
                },
            },
    {
        let Some(next)=self.padded_send(id,body,original,scratch,wire) else {
            return Err(padded_effects::Error::Protocol);
        };
        proof {
            let plain=next.transport().sent()[0];
            assert(plain.subrange(4,4+next.request_record().len() as int)==next.request_record());
        }
        if !io.write_all(wire) || !io.flush() {
            return Err(padded_effects::Error::Io);
        }
        Ok(next)
    }
}
}
