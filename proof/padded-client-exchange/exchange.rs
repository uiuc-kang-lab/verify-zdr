// Qualified stream calls in the staged stock client's request adapter.
verus! {
pub enum Exchange { SealRejected, WriteFailed, Read(ReadResult) }

pub fn exchange<P:PaddedCrypto,I:PaddedIo,D:PaddedHash>(established:Established<PaddedChannel<P>>,io:&mut I,
    body:&[u8],original:&mut[u8],send_scratch:&mut[u8],request_wire:&mut[u8],response_wire:&mut[u8],
    receive_scratch:&mut[u8],plaintext:&mut[u8])->(out:Exchange)
    requires established.valid(), old(response_wire).len()==established.approval().max_response+34,
    ensures padded_ops::zero(final(original)@) && padded_ops::zero(final(send_scratch)@),
        match out {
            Exchange::SealRejected=>final(io).observed()==old(io).observed() && final(io).received()==old(io).received(),
            Exchange::WriteFailed=>padded_effects::extension(old(io).observed(),final(io).observed(),
                padded_effects::frame(final(request_wire)@.skip(4))) && final(io).received()==old(io).received(),
            Exchange::Read(r)=>{
                let after=old(io).observed()+padded_effects::frame(final(request_wire)@.skip(4));
                let receipt=padded_effects::frame(D::digest(final(response_wire)@.skip(4))@);
                &&& padded_ops::zero(final(receive_scratch)@)
                &&& !(r is Delivered) ==> padded_ops::zero(final(plaintext)@)
                &&& !(r is WrongCapacity)
                &&& r is Stopped ==> final(io).observed()==after && exists|k:int| 0<=k<final(response_wire).len()
                    && final(io).received()==old(io).received()+final(response_wire)@.take(k)
                &&& !(r is Stopped) ==> final(io).received()==old(io).received()+final(response_wire)@
                    && padded_effects::extension(after,final(io).observed(),receipt)
                &&& r matches ReadResult::Delivered(status,n) ==> {
                    let m=final(plaintext)@.take(n as int);
                    &&& final(io).observed()==after+receipt && status==m[9]
                    &&& exists|p:PaddedAwaiting<P>| {
                        let raw=P::open_model(p.transport().receive_key(),0,Seq::empty(),final(response_wire)@.skip(4));
                        &&& p.valid() && p.approval()==established.approval()
                        &&& p.transport().session()==established.transport().session()
                        &&& p.transport().transcript()==established.transport().transcript()
                        &&& p.request_id()==seq![0u8,0,0,0,0,0,0,0] && p.request_record()==padded_packet::request(p.request_id(),body@)
                        &&& final(request_wire)@.skip(4)==P::seal_model(established.transport().send_key(),0,Seq::empty(),p.transport().sent()[0])
                        &&& raw.is_some() && raw.unwrap().subrange(4,4+n as int)==m
                        &&& #[trigger] records::response_valid(m,p.request_id(),established.approval().max_response as usize)
                    }
                }
            },
        },
{
    let (q,_r)=established.limits();
    let q=q as usize;
    let id=[0u8;8];
    let Some(pending)=established.padded_send(&id,body,original,send_scratch,request_wire) else {
        return Exchange::SealRejected;
    };
    let ghost reached=pending;
    if padded_effects::write_frame(io,&request_wire[4..],q+29).is_err() {return Exchange::WriteFailed;}
    let r=pending.read_and_deliver::<I,D>(io,response_wire,receive_scratch,plaintext);
    proof {
        assert(id@ =~= seq![0u8,0,0,0,0,0,0,0]);
        if let ReadResult::Delivered(status,n)=r {
            assert(records::response_valid(plaintext@.take(n as int),reached.request_id(),established.approval().max_response as usize));
        }
    }
    Exchange::Read(r)
}
}
