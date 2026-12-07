verus! {
impl<H:Crypto> Accepted<H> {
    pub fn checkpoint_session(&self)->(s:handshake::Session)
        ensures s==self.session(),s.key==self.approval().key,s.binding==self.approval().binding,
    {handshake::Session{key:self.key,binding:self.binding}}
}
}

verus! {
pub proof fn checkpoint_first<P:Primitives>(p:policy::Policy,wire:Seq<u8>,nonce:&[u8;32],a:Accepted<P::Handshake>,first:Seq<u8>)
    requires accepted::<P>(p,wire,nonce,a,first),
    ensures a.first()==first,
{}
}
