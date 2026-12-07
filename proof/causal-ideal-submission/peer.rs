// Staged in the existing dummy_epoch module. The two markers are filled with
// exact slices from its original answer operation.
#[cfg(verus_keep_ghost)]
use crate::freshness::Nonces;
verus! {
pub struct AuthenticatedRequest<C:Primitives> {
    channel:Channel<C>,
    body:usize,
    limit:u32,
    original:Ghost<Ready<C>>,
    cipher:Ghost<Seq<u8>>,
}
impl<C:Primitives> AuthenticatedRequest<C> {
    pub closed spec fn original(&self)->Ready<C> {self.original@}
    pub closed spec fn ciphertext(&self)->Seq<u8> {self.cipher@}
    pub closed spec fn length(&self)->usize {self.body}
    pub closed spec fn retained(&self)->bool {
        &&& self.channel.send_key()==self.original().channel().send_key()
        &&& self.limit==self.original().limits().1
    }
    pub closed spec fn opens(&self)->nat {self.channel.open_calls()}
    pub closed spec fn seals(&self)->nat {self.channel.seal_calls()}
    pub open spec fn valid(&self)->bool {
        let ct=self.ciphertext();
        &&& 33<=ct.len()<=self.original().limits().0+25
        &&& ct.len()==self.length()+25
        &&& self.original().channel().incoming(ct)==Some(dummy::dummy(dummy::Role::Request,(ct.len()-16) as nat))
        &&& self.retained()
        &&& self.opens()==self.original().channel().open_calls()+1
        &&& self.seals()==self.original().channel().seal_calls()
    }
    pub fn public_length(&self)->(n:usize) ensures n==self.length(), {self.body}

    pub fn reply<I:Io>(self,io:&mut I,body:usize)->(result:Result<(),Error>)
        requires self.valid(),
        ensures final(io).received()==old(io).received(),
            extension(old(io).observed(),final(io).observed(),response(self.original(),body as nat)),
            result is Ok ==> body<=self.original().limits().1 && body<=61440
                && final(io).observed()==old(io).observed()+response(self.original(),body as nat),
    {
        let ghost base=io.observed();
        let ghost full=response(self.original(),body as nat);
        proof {assert(full.take(0) =~= Seq::<u8>::empty());assert(extension(base,base,full));}
        if body>61440 || body>self.limit as usize {return Err(Error::Protocol);}
        let mut transport=self.channel;
        // ORIGINAL RESPONSE
    }
}

pub fn receive<I:Io,C:Primitives>(ready:Ready<C>,io:&mut I)->(result:Result<AuthenticatedRequest<C>,Error>)
    ensures final(io).observed()==old(io).observed(),
        result matches Ok(t) ==> t.original()==ready && t.valid()
            && final(io).received()==old(io).received()+frame(t.ciphertext())
            && admitted(ready,final(io).received(),old(io).received()),
{
    let ghost read_base=io.received();
    if ready.request>61440 {return Err(Error::Protocol);}
    // ORIGINAL REQUEST
    Ok(AuthenticatedRequest{channel:transport,body:size-25,limit:ready.response,original:Ghost(ready),cipher:Ghost(cipher@)})
}
}
